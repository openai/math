module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Leak.CapsWidth
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Leak.CapsRaysZ
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsConormAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Auction.Price

/-!
# Products and bandwidths

Both axes survive a certain conormal multiplication (including
its use in the adjoint direction). This follows from the more
quantitative chain estimate in the conormal calculus: we give it all
generators for both axes at once. See also the mixed word bound.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Leak

set_option autoImplicit false

open Ultra RM Micro

variable [Request] [Design] [Scene]
variable {I J K : Type} {l p C : Hy ℝ}

noncomputable section
open scoped Ultra.Auction

private abbrev Keys := ZIdx ⊕ Omega

private def gain (l p : ℝ) : Keys → ℂ :=
  Sum.elim (fun _ => (l : ℂ)⁻¹) (fun _ => (p : ℂ)⁻¹)

private def vf : Keys → ESU → V 4 :=
  Sum.elim Z omegaV

private theorem valid [RoughAPI] [ZAPI] (ha : Axes l p) :
    ChainValid faint (gain l p) vf where
  scalar a := by
    cases a <;> simp only [gain, Sum.elim_inl, Sum.elim_inr, norm_inv, Complex.norm_real,
      Real.norm_eq_abs] <;> aprice [ha.l_lo, ha.p_lo]
  coeff
  | .inl i => ZAPI.coeff i
  | .inr i => coeff_omegaV i
  tangent
  | .inl i => .of_forall (ZAPI.tangent i)
  | .inr i => .of_forall (isTangent_omegaV i)

private theorem covers : ChainCovers I (gain l p) vf p :=
  fun w => ⟨.inr w, .of_forall rfl⟩

omit [Request] [Design] [Scene] in
private theorem chain_eq [Period] (l p : ℝ) :
    chainFam (I := I) (gain l p) vf = mixFamily .T l p := by
  funext a; cases a <;> rfl

private theorem of_chain (ha : Axes l p) {x : Hy (CField I)} (hx : Conorm x)
    {A : Hy ℝ} (hw : Width faint A (chainFam (gain l p) vf) x) (hc : A ≲[coarse] 1) :
    Bw l p x :=
  ⟨ha, hx, A, hc, hw.reindex Sum.inl, hw.reindex Sum.inr⟩

omit [Request] [Design] [Scene] in
private theorem pick [Fintype I] (i : Hy I) : ∃ j : I, Ev (j = i) := by
  obtain ⟨j, hj⟩ := std_zero_iff.mp (Std.of_mem_finite (x := i) (.const Set.univ)
    (.of_forall (Set.toFinite _)) (.of_forall (Set.mem_univ _)))
  exact ⟨j, hj.mono Eq.symm⟩

variable [Fintype I] [Fintype J] [Fintype K] [BandAPI]

private theorem chain {x : Hy (CField I)} (hx : Bw l p x) :
    ∃ A : Hy ℝ, A ≲[coarse] 1 ∧ Width faint A (chainFam (gain l p) vf) x := by
  let A : Hy ℝ := max 1 (wnorm 1 x)
  have ht : OBall faint 1 x A :=
    RBall.iff.mpr ⟨hx.fits, .of_le (.of_forall (wnorm_nonneg ..)) (.of_forall (le_max_right ..))⟩
  refine ⟨A, ?_, ?_⟩
  · unfold A
    aprice [hx.oball.norm]
  · simp only [chain_eq]
    exact hx.mix ht (by unfold A; aprice [])

variable [RoughAPI] [ConAPI] [ZAPI]
variable {y : Hy (CField I)} {T : Hy (COp J K)}

public theorem Band.mulY {x : Hy (CField J)} (hx : Bw l p x) (hy : Bw l p y)
    (i : Hy I) (hT : Smooth faint C (-1) T) (hC : C ≲[coarse] 1) :
    Bw l p ((RM.mulY i y ⊚ T) x) := by
  obtain ⟨j, hj⟩ := pick i
  obtain ⟨_, ha, hxa⟩ := chain hx
  obtain ⟨_, hb, hyb⟩ := chain hy
  have hw := hyb.mulY_mul hy.conorm j hT hxa hx.conorm (valid hy.axes) hy.axes.p_lo covers
  refine (of_chain hy.axes ((hy.conorm.ready_mulY j hT).ap hx.conorm) hw ?_).congr ?_
  · aprice [ha, hb, hy.axes.p_hi, hC]
  · exact hj.mono (fun e => congrArg (fun i => (RM.mulY i y ⊚ T) x) e)

public theorem Band.mulY_adj {x : Hy (CField K)} (hx : Bw l p x) (hy : Bw l p y)
    (i : Hy I) (hT : Smooth faint C (-1) T) (hC : C ≲[coarse] 1) :
    Bw l p ((RM.mulY i y ⊚ T)† x) := by
  obtain ⟨j, hj⟩ := pick i
  obtain ⟨_, ha, hxa⟩ := chain hx
  obtain ⟨_, hb, hyb⟩ := chain hy
  have hw := hyb.dag_mulY_mul hy.conorm j hT hxa hx.conorm (valid hy.axes) hy.axes.p_lo covers
  refine (of_chain hy.axes ((hy.conorm.ready_mulY j hT).adj hx.conorm) hw ?_).congr ?_
  · aprice [ha, hb, hy.axes.p_hi, hC]
  · exact hj.mono (fun e => congrArg (fun i => (RM.mulY i y ⊚ T)† x) e)

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Leak
