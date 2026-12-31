module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.Wave.ReductionAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.GalerkinAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.RectanglePersist

import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.SymProof
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.Wave.Resid
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDEPrincipalCalc
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsTX
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.Ein.Evolution

/-!
# Persistence over finite slabs — proof

Apply the first-order regularity theorem to the state encoding displacement and
gradient, as for smooth upgrade in `Wave/Theory.lean`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS

open scoped VacuumCollapse.Extensions.Matrix

set_option autoImplicit false

sb_fix_matrix

open SmoothBranching.Extensions
open _root_.Set PDE
open scoped _root_.ContDiff Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

abbrev FieldType {A B : Prop} (_ : A → B) := B

lemma persistWave [Wave.ReductionAPI] [GalerkinAPI] : FieldType @Persist.wave := by
  intro P E _ _ _ _ _ _ W a b τ hτ p u n hn pp pu hu hpu hp hd he hr
  obtain ⟨R⟩ := Wave.ReductionAPI.exists_reduction W
  let P' := Wave.pack p (W.resid p u)
  let s (x : V 4) := (u x, R.enc ((p x, u x), grad u x))
  let D := slab (Ioo a b)
  have cU (x) (hx : x ∈ D) := hu.contDiffAt ((isOpen_slab isOpen_Ioo).mem_nhds hx)
  have cP (x) (hx : x ∈ D) := hp.contDiffAt ((isOpen_slab isOpen_Ioo).mem_nhds hx)
  have low : (12 : ℕ∞ω) ≤ n + 12 := le_add_self
  have state : ContDiffOn ℝ 10 s D := by
    have u' := hu.of_le (by decide : (10 : ℕ∞ω) ≤ 12)
    have p' := hp.of_le ((by decide : (10 : ℕ∞ω) ≤ 12).trans low)
    have g' : ContDiffOn ℝ 10 (grad u) D :=
      fun x hx => ((cU x hx).grad (by decide)).contDiffWithinAt
    exact u'.prodMk ((R.enc_smooth.of_le (by decide)).comp ((p'.prodMk u').prodMk g')
      (fun x hx => ⟨hpu x hx, trivial⟩))
  -- Regularity of parameter tuple and data of the symmetric system.
  have toParam : n + 6 ≤ n + 12 := add_le_add le_rfl (by decide)
  have toGrad : n + 6 + 1 ≤ n + 12 := by
    rw [add_assoc]
    exact add_le_add le_rfl (by decide)
  have param : ContDiffOn ℝ (n + 6) P' D :=
    ((hp.of_le toParam).prodMk
      (fun x hx => ((cP x hx).grad toGrad).contDiffWithinAt)).prodMk (hr.of_le toParam)
  have init : ContDiff ℝ (n + 6) (slice s τ) := by
    have ps : ContDiff ℝ (n + 6) (slice p τ) := contDiffOn_univ.mp
      ((hp.of_le toParam).comp (contDiffOn_const.tx contDiffOn_id) (fun _ _ => hτ))
    have dg : ContDiff ℝ (n + 6) (slice (grad u) τ) := by
      refine contDiff_pi.mpr (Fin.cases (he.of_le toParam) (fun i => ?_))
      have eq : (fun x => slice (grad u) τ x i.succ) = pd i (slice u τ) :=
        funext fun x =>
          (pd_tx_right ((cU (tx τ x) hτ).differentiableAt (by decide)) i).symm
      rw [eq]
      exact hd.pd i toGrad
    have hm : n + 6 ≤ ∞ := add_le_add hn (by decide : (6 : ℕ∞ω) ≤ ∞)
    have ds := hd.of_le toParam
    exact ds.prodMk (contDiffOn_univ.mp ((R.enc_smooth.of_le hm).comp
      ((ps.prodMk ds).prodMk dg).contDiffOn (fun x _ => ⟨hpu (tx τ x) hτ, trivial⟩)))
  have res (x) (hx : x ∈ D) : R.S.resid P' s x = 0 := by
    refine (R.resid (W.resid p u) ((cP x hx).of_le (le_trans (by decide) low))
      ((cU x hx).of_le (by decide)) (hpu x hx)).trans ?_
    rw [sub_self, map_zero]
  have perParam : PerOn (Ioo a b) P' :=
    (pp.prodMk (PerOn.pi (pp.pd isOpen_Ioo))).prodMk (W.perOn_resid isOpen_Ioo pp pu)
  have perState : PerOn (Ioo a b) s :=
    pu.prodMk (((pp.prodMk pu).prodMk (PerOn.pi (pu.pd isOpen_Ioo))).comp R.enc)
  suffices ∀ k : ℕ, ↑k ≤ n → ContDiffOn ℝ k s D by
    obtain ⟨m, rfl⟩ := WithTop.ne_top_iff_exists.mp (ne_top_of_le_ne_top (by decide) hn)
    exact contDiffOn_iff_forall_nat_le.mpr fun k hk => (this k (WithTop.coe_le_coe.mpr hk)).fst
  intro k hk
  have lower := add_le_add hk (le_refl (6 : ℕ∞ω))
  exact R.S.reg hτ perParam perState state (fun x hx => (R.dom ..).mpr (hpu x hx))
    (param.of_le lower) (init.of_le lower) (contDiffOn_const.congr res)

public theorem makePersist [Wave.ReductionAPI] [GalerkinAPI] : Persist where
  wave := persistWave
  ein Λ _ _ _ hτ _ _ _ hn pS pg hg hs hS hd he hr :=
    persistWave Ein.W hτ hn (Ein.perPar (Λ := Λ) isOpen_Ioo pS) pg hg
      (fun x hx => Ein.dom (hs x hx))
      (fun _ hx => (Ein.cdPar Λ
        (hS.contDiffAt ((isOpen_slab isOpen_Ioo).mem_nhds hx))).contDiffWithinAt)
      hd he (hr.congr fun x hx => Ein.resid (hs x hx).isSymm)

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.PRS] attribute [instance] SmoothBranching.PRS.makePersist

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS
