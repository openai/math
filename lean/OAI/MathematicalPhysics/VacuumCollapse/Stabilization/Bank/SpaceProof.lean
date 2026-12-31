module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Bank.SpaceAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.IVMixedGround
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.TendsCAt.IVBankTransfer
import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.StabRegAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsTX
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsNem
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsCompact
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Bank

open scoped Names

open_stabilization_methods

open Stabilization

/-!
# Smooth convergence transfer to cyclic gauges

For a sufficiently high regularity plot, the jet sections on a compact
box have a smooth dependence via Nemytskii. Since the norm of the sections
controls the cyclic gauge, the same holds as a plot into the Banach space
of that gauge (`transfer`). This works for convergence of plots too.
-/

set_option autoImplicit false
noncomputable section

open SmoothBranching SmoothBranching.Extensions
open Stabilization.Branching

open _root_.Set _root_.Filter
open scoped Topology _root_.ContDiff SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed
open SmoothBranching.Ground Stabilization.Branching.Ground SmoothBranching.Micro Stabilization.Branching.Micro SmoothBranching.Stab Stabilization.Branching.Stab

variable {E X ι : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup X] [NormedSpace ℝ X]
  {P : ℝ} {j m : ℕ} {l : Filter ι} {f : ι → X → Ground E} {g : X → Ground E} {x : X}

private def box (P : ℝ) : Set (V 4) := Metric.closedBall 0 (max P (1/2))

private lemma compact : IsCompact (box P) := isCompact_closedBall ..

private local instance : CompactSpace (box P) := isCompact_iff_compactSpace.mp compact

private abbrev Periods {F : Type} (P : ℝ) (u : Ground F) :=
  u.Per univ ∧ Function.Periodic u P

private lemma reduce {F : Type} (hp : 0 < P) {u : Ground F} (hu : Periods P u) (z : V 4) :
    ∃ d : V 4, z + d ∈ box P ∧ Function.Periodic u.uncurry d := by
  obtain ⟨k, hk⟩ := (existsUnique_add_zsmul_mem_Ico hp (z 0) 0).exists
  rw [zero_add] at hk
  obtain ⟨n, e⟩ := PDE.exists_reduce (sp z)
  refine ⟨tx (k • P) (PDE.latt n), ?_, fun w => ?_⟩
  · rw [box, Metric.mem_closedBall, dist_zero_right]
    conv => lhs; arg 1; lhs; rw [← tx_sp z]
    rw [← tx_add, norm_tx, ← e, Real.norm_of_nonneg hk.1]
    exact max_le_max hk.2.le (PDE.norm_reduce_le _)
  · rw [uncurry, uncurry, Pi.add_apply, tx_zero, sp_add, sp_tx, hu.2.zsmul]
    exact hu.1 _ (mem_univ _) _ n

private abbrev Sections (P : ℝ) (j : ℕ) (E : Type)
    [NormedAddCommGroup E] [NormedSpace ℝ E] :=
  (i : Fin (j+1)) → C(box P, V 4 [×i]→L[ℝ] E)

private abbrev Space (P : ℝ) (j : ℕ) (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] :=
  (cyclic_valid (E := E) (P := P) (k := j)).Space

private local instance : NormedAddCommGroup (Space P j E) :=
  cyclic_valid.normed fun _ h => funext fun _ => funext fun z =>
    norm_le_zero_iff.mp (Iso_eval h.2 (mem_univ _) z)

private lemma le {j : ℕ} (i : Fin (j+1)) : (i.val : ℕ∞ω) ≤ j :=
  Nat.cast_le.mpr (Nat.lt_succ_iff.mp i.isLt)

private structure Reads (u : Ground E) (s : Sections P j E) : Prop where
  cd : ContDiff ℝ j u.uncurry
  jet (i) (z : box P) : iteratedFDeriv ℝ i.val u.uncurry z = s i z

private def graph : Submodule ℝ (Sections P j E × Space P j E) where
  carrier := {p | Reads p.2.val p.1}
  zero_mem' := ⟨contDiff_const, fun i z => by
    change iteratedFDeriv ℝ _ (0 : V 4 → E) _ = 0; simp⟩
  add_mem' {p q} (h : Reads _ _) (g : Reads _ _) := ⟨h.cd.add g.cd, fun i z =>
    (iteratedFDeriv_add_apply (h.cd.of_le (le i)).contDiffAt
      (g.cd.of_le (le i)).contDiffAt).trans (congrArg₂ _ (h.jet i z) (g.jet i z))⟩
  smul_mem' a _ (h : Reads _ _) := ⟨contDiff_const.smul h.cd, fun i z =>
    (iteratedFDeriv_const_smul_apply (h.cd.of_le (le i)).contDiffAt).trans
      (congrArg (a • ·) (h.jet i z))⟩

private lemma Reads.bound {u : Ground E} {s : Sections P j E}
    (h : Reads u s) (hp : 0 < P) (hu : Periods P u) : Cyclic P j u ‖s‖ := by
  have c : u.Class j univ := fun _ _ _ => h.cd.contDiffAt
  refine ⟨hu, (Iso_jnorm_iff Span.univ c).mpr
    ⟨norm_nonneg s, fun z _ => jnorm_le_iff.mpr fun k hk => ?_⟩⟩
  obtain ⟨d, hd, pd⟩ := reduce hp hu z
  let i : Fin (j+1) := ⟨k, Nat.lt_succ_of_le hk⟩
  calc
    _ = ‖iteratedFDeriv ℝ i.val u.uncurry (z+d)‖ := by
      rw [← iteratedFDeriv_comp_add_right, funext pd]
    _ = ‖s i ⟨_,hd⟩‖ := congrArg _ (h.jet i ⟨_,hd⟩)
    _ ≤ ‖s i‖ := ContinuousMap.norm_coe_le_norm _ _
    _ ≤ ‖s‖ := norm_le_pi_norm s i

open Classical in
private def save (P : ℝ) (j : ℕ) (u : Ground E) : Space P j E :=
  if h : (Cyclic P j).mem u then ⟨u,h⟩ else 0

private def snap (P : ℝ) (j : ℕ) (u : Ground E) : Sections P j E :=
  fun i => ContinuousMap.mkD (fun z => iteratedFDeriv ℝ i.val u.uncurry z) 0

private def Regular (P : ℝ) (j : ℕ) (u : Ground E) :=
  (snap P j u, save P j u) ∈ graph ∧ (save P j u).val = u

private lemma regular (hp : 0 < P) {u : Ground E} (hu : Periods P u)
    (h : ∀ z ∈ box P, ContDiffAt ℝ j u.uncurry z) : Regular P j u := by
  have c : ContDiff ℝ j u.uncurry := by
    rw [contDiff_iff_contDiffAt]
    intro z
    obtain ⟨d, hd, pd⟩ := reduce hp hu z
    exact ((h _ hd).comp z (contDiffAt_id.add contDiffAt_const)).congr_of_eventuallyEq
      (.of_forall fun _ => (pd _).symm)
  have r : Reads u (snap P j u) := ⟨c, fun i z =>
    (ContinuousMap.mkD_apply_of_continuous
      ((c.continuous_iteratedFDeriv (le i)).comp continuous_subtype_val)).symm⟩
  unfold Regular
  erw [save, dite_eq_left ⟨_, r.bound hp hu⟩]
  exact ⟨r,rfl⟩

section

variable (ht : ∀ z, TendsCAt (j+m : ℕ) l
    (fun i z => (f i z.1).uncurry z.2) (fun z => (g z.1).uncurry z.2) (x,z))
include ht

private lemma snap_plot (P : ℝ) :
    TendsCAt m l (fun i y => snap P j (f i y)) (fun y => snap P j (g y)) x := by
  have step (z) (k r : ℕ) (h : k+r ≤ j+m) : TendsCAt r l
      (fun i z => iteratedFDeriv ℝ k (f i z.1).uncurry z.2)
      (fun z => iteratedFDeriv ℝ k (g z.1).uncurry z.2) (x,z) := by
    induction k generalizing r with
    | zero =>
      simp only [iteratedFDeriv_zero_eq_comp]
      exact ((ht z).of_le (Nat.cast_le.mpr (show r ≤ j+m by omega))).post
        (continuousMultilinearCurryFin0 ℝ (V 4) E).symm.contDiff.contDiffAt
    | succ k ih =>
      simp only [iteratedFDeriv_succ_eq_comp_left]
      exact ((ih (r+1) (by omega)).fderiv2 (m := (r:ℕ∞ω)) (by rw [Nat.cast_succ])).post
        (continuousMultilinearCurryLeftEquiv ℝ (fun _ => V 4) E).symm.contDiff.contDiffAt
  let γ : C(box P, V 4) := ⟨_, continuous_subtype_val⟩
  exact TendsCAt.pi fun i => TendsCAt.mkD (γ := γ) (fun _ => step _ i m (by omega)) (by simp)

private lemma sends [CompleteSpace E]
    (hp : 0 < P) (hf : ∀ᶠ i in l, ∀ y, Periods P (f i y)) (hg : ∀ y, Periods P (g y)) :
    Sends P j m l f g x := by
  have : CompleteSpace (Space P j E) := cyclic_valid.completeSpace cyclic_strong.complete
  have hj : (j : ℕ∞ω) ≤ (j+m : ℕ) := Nat.cast_le.mpr (by omega)
  have rf : ∀ᶠ w in l ×ˢ 𝓝 x, Regular P j (f w.1 w.2) := by
    refine ((tendsto_fst.eventually hf).and (compact.eventually_all (p := fun w z =>
      ContDiffAt ℝ j (f w.1 w.2).uncurry z) ?_)).mono fun _ h => regular hp (h.1 _) h.2
    intro z _
    have h := (ht z).eventually_contDiffAt hj (by simp)
    rw [nhds_prod_eq] at h
    exact (tendsto_prodAssoc.eventually h).mono fun w hw =>
      hw.comp w.2 (contDiffAt_const.prodMk contDiffAt_id)
  have rg : ∀ᶠ y in 𝓝 x, Regular P j (g y) := by
    refine (compact.eventually_all (p := fun y z =>
      ContDiffAt ℝ j (g y).uncurry z) ?_).mono fun y => regular hp (hg y)
    intro z _
    have h := ((ht z).contDiffAt.of_le hj).eventually (by simp)
    rw [nhds_prod_eq] at h
    exact h.mono fun w hw => hw.comp w.2 (contDiffAt_const.prodMk contDiffAt_id)
  have t : TendsCAt m l (fun i y => save P j (f i y)) (fun y => save P j (g y)) x := by
    refine (snap_plot ht P).transfer graph ?_ (rf.mono fun _ h => h.1) (rg.mono fun _ h => h.1)
    exact fun p h => Gauge.Valid.Space.ball_iff.mp (Reads.bound h hp p.2.ball.1)
  have e := rg.self_of_nhds.2
  constructor
  · rw [← e]; exact (save P j (g x)).mem
  · rw [← e, ← Gauge.tendsto_around_iff]
    exact (Gauge.tendsto_around_iff.mpr (cyclic_valid.tendsto_iff.mp t.tendsto)).congr'
      (rf.mono fun _ h => h.2)
  · rw [← e, ← Gauge.tendsto_around_iff]
    exact (Gauge.tendsto_around_iff.mpr (cyclic_valid.tendsto_iff.mp
      t.contDiffAt.continuousAt.tendsto)).congr' (rg.mono fun _ h => h.2)
  · intro Y _ _ _ G d h lt
    rw [← e, cyclic_valid.smoothNear_src_iff] at h
    exact (t.post (h.contDiffAt lt)).congr (rf.mono fun _ h => congrArg G h.2)
      (rg.mono fun _ h => congrArg G h.2)

end

variable [CompleteSpace E]

private theorem cyclic {F : ι → Ground E} {G : Ground E} (hp : 0 < P)
    (ht : TendsCOn j l (fun i => (F i).uncurry) G.uncurry univ)
    (hf : ∀ᶠ i in l, Periods P (F i)) (hg : Periods P G) :
    (Cyclic P j).mem G ∧ (Cyclic P j).Tendsto F l G := by
  have t := sends (f := fun i _ => F i) (g := fun _ => G)
    (x := (0:ℝ)) (l := l) (j := j) (m := 0)
    (fun z => contDiffAt_snd.tendsCAt.andThen (ht z trivial)) hp
    (hf.mono fun _ h _ => h) (fun _ => hg)
  exact ⟨t.mem, fun _ h =>
    (tendsto_id.prodMk tendsto_const_nhds).eventually (t.tendsto _ h)⟩

variable [LoadAPI]

private theorem plain {F : ι → V 4 → E} {G : V 4 → E} (hp : 0 < P)
    (ht : TendsCOn j l F G eastWindow) :
    (Cyclic P j).mem (load P G) ∧ (Cyclic P j).Tendsto (fun i => load P (F i)) l (load P G) :=
  cyclic hp (load_tends hp ht)
    (.of_forall fun _ => ⟨load_per _ _, load_periodic hp _⟩)
    ⟨load_per _ _, load_periodic hp _⟩

public theorem makeSpaceAPI : SpaceAPI where
  tendsto_cyclic hp ht := cyclic hp ht
  load_sends hp ht := sends (load_plot hp ht) hp
    (.of_forall fun _ _ => ⟨load_per _ _, load_periodic hp _⟩)
    (fun _ => ⟨load_per _ _, load_periodic hp _⟩)
  load_mem hp hf := (plain (l := pure ()) hp (fun z hz => (hf z hz).tendsCAt)).1
  load_tendsto hp ht := (plain hp ht).2
  load_bounded {A E} _ _ _ _ _ {P j} hp {p} h L ht := by
    obtain ⟨δ, hδ, k⟩ := h.around_iff.mp ((plain hp ht).2 1 zero_lt_one)
    refine ⟨δ⁻¹, Gauge.op_of_unit h cyclic_valid (fun a _ _ => ?_) (fun y hy => ?_)⟩
    · rw [map_smul, load_smul]
    · have z : load P (0 : V 4 → E) = 0 := by
        simpa using load_smul P 0 (0 : V 4 → E)
      have t := cyclic_valid.smul δ⁻¹ (k (δ • y)
        (by simpa [abs_of_pos hδ] using h.smul δ hy))
      dsimp only at t
      rwa [z, sub_zero, map_smul, load_smul, inv_smul_smul₀ hδ.ne',
        abs_of_pos (inv_pos.mpr hδ), mul_one] at t

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] Stabilization.Bank.makeSpaceAPI

end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Bank
