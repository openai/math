module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.SignWave
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.ParaPDOAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.PDOOp

/-!
# Good frame bounds and comparison with model operators
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro

set_option autoImplicit false

@[expose] public section

noncomputable section

open scoped Extensions.Matrix

open Filter Set Ultra
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
sb_fix_matrix

variable {n : ℕ} {I J : Type} {b : Budget} {s m g : ℝ}

lemma RBall.signlevel {x : Hy (FSeq n (Bool × I))}
    (hx : OBall b (waveWt s) x 1) (v : Bool) :
    OBall b (vsob (signLevel s v)) (bpr v x) 1 := by
  refine hx.mapBall (.of_forall ?_)
  cases v
  · exact fun _ h => h.wave_bpr_false
  · exact fun _ h => h.wave_bpr_true

lemma RBall.of_signlevel {x : Hy (FSeq n (Bool × I))}
    (hx : ∀ v, OBall b (vsob (signLevel s v)) (bpr v x) 1) :
    OBall b (waveWt s) x 1 := by
  suffices OBall b (waveWt s) (∑ v, Micro.binj v (Micro.bpr v x)) 1 by
    simpa only [sum_binj_bpr] using this
  refine RBall.sum fun v _ => (hx v).mapBall (.of_forall ?_)
  cases v
  · exact fun _ h => h.wave_binj_false
  · exact fun _ h => h.wave_binj_true

namespace FrameCalc
open scoped RealArith

private lemma level (r s : ℝ) (v : Bool) :
    r + signLevel s v = signLevel (r+s) v := by
  cases v
  · rfl
  · exact (add_sub_assoc ..).symm

private lemma bdD {D : Hy (FOp n (Bool × I) (Bool × I))}
    (h : ∀ σ v, OrdOp b (signLevel s v) (bentry D σ v)) (r : ℝ) :
    OBd b (waveWt (r+s)) (vsob r) D 1 := by
  refine .of_ap_one fun _ hx => .of_bpr fun σ => ?_
  simp only [bpr_eq_sum_bentry]
  exact RBall.sum fun v _ => ((h σ v).bd_le (level ..).le).ap_one (hx.signlevel v)

private lemma bdE {E : Hy (FOp n (Bool × I) (Bool × I))}
    (h : ∀ v σ, OrdOp b (-signLevel s v) (bentry E v σ)) (r : ℝ) :
    OBd b (vsob r) (waveWt (r+s)) E 1 := by
  refine .of_ap_one fun _ hx => RBall.of_signlevel fun v => ?_
  simp only [bpr_eq_sum_bentry]
  exact RBall.sum fun σ _ => ((h v σ).bd_le (by rarith [level r s v])).ap_one (hx.bpr σ)

variable [QuantAPI] [Fintype I] [Fintype J]
variable {w : Hy (WC n I)} {F : Hy (SignFrame n I)}

section

variable [DecidableEq I] [DecidableEq J]
variable {u : Hy (WC n J)} {F' : Hy (SignFrame n J)}
variable {a : Hy (MSym n I J)} {A : Hy (FOp n I J)} {full : Bool}

private lemma mask (hF : GoodFrame b s w F) (hF' : GoodFrame b s u F')
    (he : ∀ z : Hy (PS n), 1 ≺[b] brk z.2 → Ev (a z ≠ 0 → w.a z.1 = u.a z.1))
    (ha : Quant b m g a A full) (hg : g ≤ 99/100) :
    Quant b m g (sdiag fun _ => a) (F'.D ∘ₗ (bdiag fun _ => A) ∘ₗ F.E) full := by
  have hg' : g ≤ 1 := by rarith [hg]
  let B : Hy (FOp n (Bool × I) (Bool × J)) := bdiag fun _ => A
  have comm (σ v : Bool) : Quant b (m + signLevel s v) g 0
      (bentry (F'.D ∘ₗ B - B ∘ₗ F.D) σ v) full := by
    simp only [B, bentry_sub, bentry_comp_bdiag, bentry_bdiag_comp]
    have x := (((hF'.qD σ v).gain g hg' ha.nonneg).asFull _).comp ha hg
    have y := ha.comp (((hF.qD σ v).gain g hg' ha.nonneg).asFull _) hg
    refine (x.order |>.sub y).congrHigh fun z hz => (he z hz).mono fun h => ?_
    simp only [Pi.sub_apply, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one]
    by_cases e : a z = 0
    · simp [e]
    · rw [WC.encSym_congr (h e), sub_self]; rfl
  have diff : Quant b m g 0 ((F'.D ∘ₗ B - B ∘ₗ F.D) ∘ₗ F.E) full := by
    refine Quant.ofBlocks (fun σ τ => ?_) ha.nonneg
    simp only [bentry_comp]
    change Quant _ _ _ 0 _ _
    rw [show (0 : Hy (MSym n I J)) = (fun [UIdx] => ∑ _ : Bool, 0) by funext; simp]
    refine Quant.sum (fun v _ => ?_) ha.nonneg
    exact (((comm σ v).comp (((hF.qE v τ).gain g hg' ha.nonneg).asFull _) hg).order).congrHigh
      fun _ _ => .of_forall (Matrix.zero_mul _)
  have base : Quant b m g (sdiag fun _ => a) B full :=
    Quant.bdiag (fun _ => ha) ha.nonneg
  simpa only [zero_add, LinearMap.sub_comp, LinearMap.comp_assoc, SignFrame.DE,
    LinearMap.comp_id, sub_add_cancel] using diff.add base

end

section

variable [DecidableEq I]

lemma sandwich (hF : GoodFrame b s w F) {R : Hy (FOp n (Bool × I) (Bool × I))}
    (h : ∀ v v', OrdOp b (m - signLevel s v + signLevel s v') (bentry R v v')) :
    OrdOp b m (F.D ∘ₗ R ∘ₗ F.E) := by
  refine .of_bentry fun σ τ => ?_
  simp only [bentry_comp]
  refine OrdOp.sum fun v _ => ?_
  have hr : OrdOp b (m - signLevel s v) (∑ v', bentry R v v' ∘ₗ bentry F.E v' τ) :=
    OrdOp.sum fun v' _ => ((h v v').comp (hF.qE v' τ).ord).cong_order (by rarith)
  exact ((hF.qD σ v).ord.comp hr).cong_order (by rarith)

variable {A B : Hy (FOp n I I)}

lemma sandwich_boost (hF : GoodFrame b s w F)
    (ha : OrdOp b (m+1) A) (hb : OrdOp b m B) :
    OrdOp b m (F.D ∘ₗ accelBoost A B ∘ₗ F.E) := by
  refine sandwich hF fun v v' => ?_
  simp only [bentry_accelBoost]
  cases v
  · exact .zero
  cases v'
  · exact ha.cong_order (by simp only [signLevel_true, signLevel_false]; rarith)
  · exact hb.cong_order (by rarith)

omit [DecidableEq I] in
private lemma ord_diff {a : Hy (MSym n I I)}
    (h : Quant b m g a A) (h' : Quant b m g a B) :
    OrdOp b (m-g) (A-B) := by
  apply Quant.ordZero (full := false)
  simpa only [sub_self] using h.sub h'

private lemma diffBoost {k : ℕ} {w' : Hy (WC n I)}
    {m0 m1 : Hy (MSym n I I)} {G : Hy (FOp n (Bool × I) (Bool × I))}
    (h : BoostModel b k s w w' m0 m1 F)
    (hG : OrdOp b m (F.signed G - F.signed w.modelGen))
    (hA : Quant b 1 (98/100) (Complex.I • m0) A)
    (hB : Quant b 0 (98/100) m1 B)
    (hm : m ≤ -(98/100)) :
    OrdOp b (-(98/100)) (F.signed (G + accelBoost A B) - F.signed (w.boostedModel m0 m1)) := by
  have h₀ := ord_diff hA (((h.clean0.quant.gain _).smul_const Complex.I).lite)
  have h₁ := ord_diff hB (h.clean1.quant.gain _).lite
  have h₂ := sandwich_boost h.toGoodFrame (m := -(98/100)) (h₀.cong_order (by rarith))
    (h₁.cong_order (by rarith))
  simp only [WC.boostedModel, SignFrame.signed_add, map_smul]
  refine ((hG.mono_order hm).add h₂).congr (.of_forall ?_)
  intro i
  have eq (a c d e : FOp n I I) :
      accelBoost (a-c) (d-e) = accelBoost a d - accelBoost c e := by
    rw [eq_sub_iff_add_eq, ← accelBoost_add, sub_add_cancel, sub_add_cancel]
  rw [eq, LinearMap.sub_comp, LinearMap.comp_sub]
  exact sub_add_sub_comm ..

end

theorem frameAPI : SignFrameAPI where
  bdD h := bdD (fun σ v => (h.qD σ v).ord)
  bdE h := bdE (fun v σ => (h.qE v σ).ord)
  bdDdot h := bdD (fun σ v => (h.psDdot σ v).ord)
  bdEdot h := bdE (fun v σ => (h.psEdot v σ).ord)
  maskOn := mask
  diffBoost := diffBoost

/-! ## Comparing actual generators to model -/

omit [QuantAPI] in
lemma tor_linear {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : Hy (V n → E)}
    (hf : f ≲g[b, torGauge (sob s)] 1) (L : E →ₗ[ℝ] F) :
    (fun x => L (f x)) ≲g[b, torGauge (sob s)] 1 := by
  obtain ⟨_, hf, h⟩ := hf
  refine ⟨_, hf.mono (fun h => TorBall.clm h L.toContinuousLinearMap), ?_⟩
  simpa only [one_mul] using (Budget.Bound.const (b := b) ‖L.toContinuousLinearMap‖).mul h

private lemma diffGen [DecidableEq I]
    (hF : GoodFrame b s w F) (M P : Hy (WC.MulOp n I))
    (hm : ∀ Q : WC.Probe n I, OrdOp b (-20) ((M - rmult : WC.MulOp n I) (fun x => Q (w x))))
    (hp : ∀ Q : WC.Probe n I, OrdOp b (-20) ((P - rmult : WC.MulOp n I) (fun x => Q (w x)))) :
    OrdOp b (-10) (F.signed (WC.gen M P w) - F.signed w.modelGen) := by
  simp only [SignFrame.signed_sub, WC.modelGen, WC.gen_sub_mul, WC.genVar_eq, WC.accel_eq]
  change OrdOp _ _ (F.D ∘ₗ accelBoost _ _ ∘ₗ F.E)
  apply sandwich_boost hF
  · simp only [WC.disp_term, WC.term_apply, LinearMap.comp_id]
    refine .add (.add (.sum fun i _ => .sum fun j _ => ?_) (.sum fun i _ => ?_))
      ((hp _).mono_order (by rarith))
    · exact ((hm _).comp ((OrdOp.diff i).comp (.diff j))).mono_order (by rarith)
    · exact ((hm _).comp (.diff i)).mono_order (by rarith)
  · simp only [WC.velo_term, WC.term_apply, LinearMap.comp_id]
    exact .add (.rsmul (.sum fun i _ => ((hm _).comp (.diff i)).mono_order (by rarith))
      (.const _)) ((hm _).mono_order (by rarith))

variable [SignSymbolAPI] [ParaPDOAPI]

omit [QuantAPI] in
private lemma para {c : Hy (ParaCfg n)} {f : Hy (V n → Matrix J I ℂ)}
    (hc : ParaCfg.SignLimited b c) (hn : n ≤ 4) (hf : f ≲g[b, torGauge (sob 50000)] 1) :
    OrdOp b (-20) (c.pmul f - rmult f) := by
  obtain ⟨_, ⟨_, hd, hs, ha⟩, hi, ho⟩ := (quant_rmult hn hf).approx (-20) (.inl rfl)
  have hn' : (n:ℝ) ≤ 4 := by exact_mod_cast hn
  exact (ParaPDOAPI.pmul_sub_qt hc.1 hc.2 hf ha ⟨hd, by rarith [hs], by rarith [hd]⟩
    (B := 35) (by simpa only [zero_sub] using! hi) (by rarith)
    (by rarith [hn']) (by rarith [hn']) _).sub_trans ho.sub_symm

omit [ParaPDOAPI] in
private lemma actual [DecidableEq I]
    (hF : GoodFrame b s w F) (hall : ∀ r : ℝ, w ≲g[b, torGauge (sob r)] 1) :
    OrdOp b (-10) (F.signed w.trueGen - F.signed w.modelGen) := by
  have h (Q : WC.Probe n I) := ord_diff
    (quant_vmulOp (fun r => tor_linear (hall r) Q) 35).lite
    (quant_rmult hF.base.dim (tor_linear (hall _) Q)).lite
  exact diffGen hF vmulOp vmulOp
    (fun Q => (h Q).mono_order (by rarith))
    (fun Q => (h Q).mono_order (by rarith))

theorem compareAPI : SignCompareAPI where
  ord_pmul_sub_rmult := para
  diffTrue := actual
  diffPara hF c d hc hd := diffGen hF c.pmul d.pmul
    (fun Q => para hc hF.base.dim (tor_linear hF.base.tor Q))
    (fun Q => para hd hF.base.dim (tor_linear hF.base.tor Q))

end FrameCalc

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro
