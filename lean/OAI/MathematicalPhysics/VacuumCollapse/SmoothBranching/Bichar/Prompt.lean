module
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar.API
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorNormalAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorGeoAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorPush
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar.Geometric
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorSpaceChart
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorPathAPI

/-!
# Prompt paths are rays

Bridge from causality via affine geodesics to bicharacteristics.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar

set_option autoImplicit false

open Set Lor
open scoped Matrix.Norms.Elementwise

/-- A nonconstant prompt path in a sliced geometry comes from a bicharacteristic.
Record that the whole ray segment lies in the path image; useful if the path
is constrained further inside `U`. -/
public lemma through_of_prompt [NormalAPI] [GeoAPI] [CurvatureAPI] [PushAPI]
    {g : Met} {U : Set (V 4)} {p : ℝ → V 4} {a b : ℝ}
    (ho : IsOpen U) (hg : ∀ x ∈ U, Regular g x)
    (hab : a ≤ b) (hc : (ofSlice g).CausalOn p (Icc a b)) (hm : MapsTo p (Icc a b) U)
    (hn : ¬ (ofSlice g).Chron U (p a) (p b)) (hne : p a ≠ p b) :
    ∃ ξ, Through g (p '' Icc a b) (p a 0) (sp (p a), ξ) (p b 0) ∧
      ∀ t ∈ Icc a b, (ray g (p a 0) (sp (p a), ξ) (p t 0)).1 = sp (p t) := by
  let G := ofSlice g
  have sl x hx := (hg x hx).sliced
  have reg : G.Regular 2 U :=
    regular_ofSlice sl ho (fun x hx => (hg x hx).cd.contDiffWithinAt)
  have push := (reg.of_le (by decide)).pushUp
  have nc : ∀ t ∈ Icc a b, ¬ G.Chron U (p a) (p t) :=
    fun _ ht ch => hn (push.left ch (hc.causal_of_le hm ht.2
      (Icc_subset_Icc ht.1 le_rfl)))
  obtain ⟨q, s, eq, hv, causal, null, _, _, _, geodesic⟩ := reg.null_param
    ordConnected_Icc (isLeast_Icc hab) hc hm nc
    ⟨b, right_mem_Icc.mpr hab, hne⟩
  have geo := (geoOn_flat_iff G).mp (reg.geoOn_flow q)
  have path : GeoPath g (G.life U q) (fun t => (G.flow U q t).base)
      (fun t => (G.flow U q t).vec) := {
    regular := fun _ ht => hg _ (Lor.Lives.pos_mem ht)
    null := fun _ ht => (Lor.Lives.normSq_flow ht reg).trans null
    pos := fun _ ht => (sl _ (Lor.Lives.pos_mem ht)).causal_pos
      ((Lor.Lives.flow_causal_iff ht reg).mpr causal) (Lor.Lives.flow_vec_ne_zero ht reg hv)
    deriv := fun _ ht => ⟨1, by rw [one_smul]; exact geo _ ht⟩
  }
  have h0 := reg.lives_zero (show q.base ∈ U from eq.symm ▸ hm (left_mem_Icc.mpr hab))
  let ξ := (launchPhase g (p a) q.vec).2
  have lives (t) (ht : t ∈ Icc a b) :
      Lives g (p a 0) (sp (p a), ξ) (p t 0) ∧
      (ray g (p a 0) (sp (p a), ξ) (p t 0)).1 = sp (p t) := by
    obtain ⟨live, e⟩ := geodesic t ht
    have h := path.endpoint (G.life_ordConnected ..).isPreconnected h0 live
    change (G.flow U q (s t)).base = _ at e
    rw [flow_zero, eq, e] at h
    exact ⟨h.1.lives, congrArg Prod.fst h.2⟩
  refine ⟨ξ, ⟨(lives _ (right_mem_Icc.mpr hab)).1, ?_⟩, fun t ht => (lives t ht).2⟩
  have mono : p a 0 ≤ p b 0 :=
    (hc.causal hab hm).temporal_le (temporalOn_ofSlice sl)
  rw [uIcc_of_le mono]
  intro u hu
  obtain ⟨t, ht, rfl⟩ := intermediate_value_Icc hab
    ((continuous_apply 0).comp_continuousOn hc.continuousOn) hu
  refine ⟨t, ht, ?_⟩
  change p t = tx (p t 0) (ray g (p a 0) (sp (p a), ξ) (p t 0)).1
  rw [(lives t ht).2, tx_sp]

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar
