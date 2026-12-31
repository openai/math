module

public import OAI.Analysis.PotentialTheory.BiotSavart.Periodic
public import OAI.Analysis.IncompressibleFlow.Vorticity.Chamber.RealTheory
public import OAI.Analysis.IncompressibleFlow.Vorticity.Chamber.Viscous
import OAI.Analysis.IncompressibleFlow.Vorticity.Compactness
import OAI.Analysis.IncompressibleFlow.Vorticity.Chamber.ParabolicSystem
import OAI.Analysis.ODE.CompleteFlow.Basic
import OAI.Analysis.IncompressibleFlow.Vorticity.Chamber.Energy.RealBudget
import OAI.Analysis.Calculus.JetBounds.VectorCalculus
import OAI.Tactic.Cost.PolynomialLoss

/-! # Real chambers: proofs

Integrates the energy engine, parabolic theory and vanishing viscosity.

* High norms and uniqueness (`Energy` namespace).
* Existence and continuation (`Euler`).
* Stability with distinct velocities and vorticities (`Energy` again).
-/

open OAI.Analysis.Calculus.JetBounds OAI.Analysis.Calculus.RightDerivative
open OAI.Analysis.Fourier.RectangularTorus OAI.Analysis.HeatKernel OAI.Analysis.ODE.CompleteFlow
open OAI.Analysis.PotentialTheory.BiotSavart OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

namespace OAI.Analysis.IncompressibleFlow

noncomputable section

open Filter Set _root_.MeasureTheory
open scoped Topology ContDiff NormEstimates.FastNormed FastVector

namespace Vorticity.Chamber

open scoped FastVorticity

local notation "VF" => R3 → R3

namespace Energy

section

/-! ## High norms -/

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {S : (R3 → R3) → (R3 → E) → R3 → E}

/-- Propagate through k derivatives, scale-discounted. Data regularity
`n` may exceed regularity of `u`. -/
theorem passive_budget (hS : IsTransport S) (k : ℕ) :
    ∃ c : ℕ, ∀ {a b B L R G A : ℝ} {ν : ℝ → ℝ} {v : ℝ → VF}
      {u F : ℝ → R3 → E} {n : ℕ},
      Scale k B L R → b-a ≤ 4 → 1 ≤ G → k < n →
      BRCOn ν (Icc a b) → (∀ t ∈ Icc a b, 0 ≤ ν t) →
      CxRPer n L v (Icc a b) → CxPer (k+2) L u (Icc a b) → CxRPer n L F (Icc a b) →
      TransportEquation S ν v F u (Icc a b) →
      (∀ t ∈ Icc a b, ∀ x, ‖fderiv ℝ (v t) x‖ ≤ G) →
      SpatiallyPeriodic n L (u a) → bcNorm n (u a) ≤ A →
      (∀ t ∈ Icc a b, bcNorm n (v t) ≤ B) →
      (∀ t ∈ Icc a b, bcNorm n (F t) ≤ A) →
      ∀ t ∈ Icc a b, Budget k L R (u t) (Real.exp G ^ c * (B^2*A)) := by
  obtain ⟨c, h⟩ := budget_engine hS k 4 le_rfl
  refine ⟨c, ?_⟩
  simp only [one_mul] at h
  intro a b B L R G A ν v u F n s hd hG hk hn hn' hv hu hF he hg ha hi hb hf
  have hk' : (k : ℕ∞ω)+1 ≤ n := by exact_mod_cast hk
  apply h s.pos hd s.Rpos hG hn hn' (hv.of_le hk') hu (hF.of_le (Nat.cast_le.mpr hk.le))
    he hg (s.budgets ha hk hi).1
  intro t ht M hM hm
  have := s.two
  exact ⟨hm.pair ((hu.slice t ht).smooth.of_le le_self_add) ((s.peaks (hv.slice t ht) hk
    ((hb t ht).trans (le_mul_of_one_le_right (by positivity) hG))).2 (hg t ht)),
    (s.budgets (hF.slice t ht) hk (hf t ht)).1.mono s.Rpos.le
      (hM.trans (le_mul_of_one_le_left hm.nonneg hG))⟩

lemma poly {B G : ℝ} (hB : 2 ≤ B) (hG : 1 ≤ G) :
    2 ≤ B * Real.exp G ∧ B ≤ B * Real.exp G ∧ Real.exp G ≤ B * Real.exp G := by
  have h := le_mul_of_one_le_right (show 0 ≤ B by positivity)
    (Real.one_le_exp (show 0 ≤ G by positivity))
  exact ⟨hB.trans h, h, le_mul_of_one_le_left (by positivity) (one_le_two.trans hB)⟩

theorem passive_energy (hS : IsTransport S) : HighReal (TransportEquation S) := by
  intro k
  obtain ⟨d, h⟩ := passive_budget hS (k+2)
  costs c =>
    intro a b L ν B G A v F w hL hab hd hn hB hG hl hl' hA hv hF hw he hi hb hf hg t ht
    have s : Scale (k+2) B L _ := ⟨hB, hL, hl, hl', le_rfl⟩
    have bud := h s hd hG (by omega) (.const ν) (fun _ _ => hn) hv
      (hw.of_le (by norm_cast; omega)) hF he hg (hw.slice _ (left_mem_Icc.mpr hab)) hi hb hf t ht
    apply ((bud.jetNorm (j := k) s (hw.slice t ht) (by omega) le_rfl).sup_le univ_nonempty).trans
    obtain ⟨hP, hPB, hPE⟩ := poly hB hG
    cost [hPB, hPE]

public theorem energy [KernelTheory] : RealEnergyCore where
  vorts_high_real := passive_energy .lieTwo
  impulse_high_real := passive_energy .lieOne
  passive_high_real := passive_energy .advect
  high_real k := by
    let m := k+2
    obtain ⟨D, hD, hpair⟩ := chamber_pair m
    obtain ⟨d, h⟩ := budget_engine .lieTwo m 4 hD
    costs c =>
      intro a b L ν B G H F w hL hab hd hn hB hG hl hl' hH hF hw he hi hb hf hlow hg t ht
      have s : Scale m B L _ := ⟨hB, hL, hl, hl', le_rfl⟩
      have hk : (m : ℕ∞ω)+2 ≤ ↑(k+5 : ℕ) := by norm_cast; omega
      have hk' : m < k+5 := by omega
      have hv := hH.induced_of_cxPer hw hL isCompact_Icc
      have bud := h hL hd s.Rpos hG (.const ν) (fun _ _ => hn) (hv.of_le (by exact_mod_cast hk'))
        (hw.of_le hk) (hF.of_le (Nat.cast_le.mpr hk'.le)) he hg
        (s.budgets (hw.slice _ (left_mem_Icc.mpr hab)) hk' hi).1 (by
          intro t ht M hM hm
          exact ⟨hpair hL s.Rpos (by positivity) ((hH.of_le hk).slice t ht)
            ((hw.of_le hk).slice t ht) rfl (hg t ht)
            (hlow t ht) hm (fun i =>
              ((s.budgets (hH.slice t ht) hk' (hb t ht)).2 i).mono s.Rpos.le hM),
            (s.budgets (hF.slice t ht) hk' (hf t ht)).1.mono s.Rpos.le
              (hM.trans (le_mul_of_one_le_left hm.nonneg
                (one_le_mul_of_one_le_of_one_le hD hG)))⟩) t ht
      apply ((bud.jetNorm (j := k) s (hw.slice t ht) hk'.le le_rfl).sup_le univ_nonempty).trans
      obtain ⟨hP, hPB, hPE⟩ := poly hB hG
      cost [hPB, hPE]

/-! ## Uniqueness in two continuous derivatives -/

variable {a b L : ℝ} {ν : ℝ → ℝ} {v : ℝ → VF}

omit [CompleteSpace E] in
lemma budget_zero (f : R3 → E) (R M : ℝ) :
    Budget 0 L R f M ↔ perL2 L f ≤ M := by simp [Budget]

/-- Same engine at zero energy and zero derivatives. No tame estimate
needed; exponential costs here don't matter either. -/
lemma eq_zero (hS : IsTransport S) {F u : ℝ → R3 → E}
    (hL : 0 < L) (hn : BRCOn ν (Icc a b)) (hn' : ∀ t ∈ Icc a b, 0 ≤ ν t)
    (hv : CxRPer 1 L v (Icc a b)) (hu : CxPer 2 L u (Icc a b))
    (hF : CxRPer 0 L F (Icc a b))
    (he : TransportEquation S ν v F u (Icc a b))
    (hi : u a = 0)
    (C : ℝ) (hf : ∀ t ∈ Icc a b, perL2 L (F t) ≤ C * perL2 L (u t)) :
    EqOn u 0 (Icc a b) := by
  obtain ⟨B, hb⟩ := hv.bdd 1 le_rfl
  let G := max 1 (max C B)
  have hG : 0 < G := lt_of_lt_of_le zero_lt_one (le_max_left ..)
  have hg t (ht : t ∈ Icc a b) x : ‖fderiv ℝ (v t) x‖ ≤ G :=
    (grad_le (hv.slice t ht) hL le_rfl x).trans
      ((hb t ht).trans (le_max_of_le_right (le_max_right ..)))
  obtain ⟨_, h⟩ := budget_engine hS 0 (b-a) le_rfl
  simp only [one_mul] at h
  have hi' : Budget 0 L 1 (u a) 0 := by simp [hi, budget_zero]
  intro t ht
  apply (perL2_eq_zero hL (hu.slice t ht).smooth.continuous (hu.slice t ht).per).mp
  refine le_antisymm ?_ (perL2_nonneg ..)
  refine ((budget_zero _ 1 _).mp
    (h hL le_rfl zero_lt_one (le_max_left ..) hn hn' hv hu hF he hg hi' ?_ t ht)).trans (by simp)
  intro t ht M hM hm
  constructor
  · refine hm.pair ((hu.slice t ht).smooth.of_le (by simp)) (fun i => ?_)
    intro _ his x
    rw [List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero his), List.length_nil, pow_zero,
      one_mul]
    exact (norm_partialDeriv_le i).trans (hg t ht x)
  · rw [budget_zero] at hm ⊢
    exact (hf t ht).trans (mul_le_mul (le_max_of_le_right (le_max_left ..)) hm
      (perL2_nonneg ..) hG.le)

theorem unique_passive (hS : IsTransport S) {F u u' : ℝ → R3 → E}
    (hL : 0 < L) (hn : BRCOn ν (Icc a b)) (hn' : ∀ t ∈ Icc a b, 0 ≤ ν t)
    (hv : CxRPer 1 L v (Icc a b)) (hu : CxPer 2 L u (Icc a b))
    (hu' : CxPer 2 L u' (Icc a b))
    (he : TransportEquation S ν v F u (Icc a b)) (he' : TransportEquation S ν v F u' (Icc a b))
    (hi : u a = u' a) : EqOn u u' (Icc a b) := by
  have h : TransportEquation S ν v 0 (u-u') (Icc a b) :=
    (he.sub he' hS (fun t ht => (hu.slice t ht).smooth)
      (fun t ht => (hu'.slice t ht).smooth)).congr_F (fun t _ => by ext; simp)
  have hh := eq_zero hS hL hn hn' hv (u := u-u') (hu.sub hu') (F := 0) .zero h
    (sub_eq_zero.mpr hi) 0 (by simp)
  exact fun _ ht => sub_eq_zero.mp (hh ht)

lemma l2_mul_sup {f g : VF} {M N : ℝ}
    (hf : Continuous f) (h : perL2 L f ≤ M) (hg : ∀ x, ‖g x‖ ≤ N) :
    Paid L (fun x => ‖f x‖ * ‖g x‖) (N*M) := by
  have hn := (norm_nonneg _).trans (hg 0)
  refine ((Paid.norm hf h).scale hn).mono fun x => ?_
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right (hg x) (norm_nonneg _)

variable [KernelTheory]

lemma feedback (hL : 0 < L) {w f : VF} {N : ℝ}
    (hf : SpatiallyPeriodic 1 L f) (hw : SpatiallyPeriodic 1 L w) (h : bcNorm 1 w ≤ N) :
    perL2 L (lieTwo (biotSavart L f) w) ≤
      (3 * (1 + ‖lieTwoCoeff 3 ℝ‖) * N * (bsPerC * max 1 L)) * perL2 L f := by
  have := bsPerC_pos
  have hb := (hf.biotSavart hL).smooth
  rw [mul_assoc, mul_assoc]
  refine Paid.le (tr_paid lieTwo_op ?_ ?_)
  · intro i
    apply l2_mul_sup (continuous_partialDeriv_of_contDiff hb i) _
      (fun x => (hw.norm_le (k := 1) hL x).trans h)
    apply (perL2_partialDeriv_biotSavart hL hf.smooth hf.per i).trans
    exact mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_right this.le (le_max_left ..)) (perL2_nonneg ..)
  · intro i
    apply l2_mul_sup hb.continuous _ (fun x =>
      (norm_partialDeriv_le i).trans ((grad_le hw hL le_rfl x).trans h))
    refine (perL2_biotSavart hL hf.smooth hf.per).trans ?_
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (le_max_right ..) this.le) (perL2_nonneg ..)

theorem unique_chamber {H F w w' : ℝ → VF}
    (hL : 0 < L) (hn : BRCOn ν (Icc a b)) (hn' : ∀ t ∈ Icc a b, 0 ≤ ν t)
    (hH : CxRPer 1 L H (Icc a b))
    (hw : CxPer 2 L w (Icc a b)) (hw' : CxPer 2 L w' (Icc a b))
    (he : VorticityEquation ν (induced L H w) F w (Icc a b))
    (he' : VorticityEquation ν (induced L H w') F w' (Icc a b))
    (hi : w a = w' a) : EqOn w w' (Icc a b) := by
  let v := induced L H w
  let v' := induced L H w'
  let F' t := -lieTwo (v t - v' t) (w' t)
  have hk : (1 : ℕ∞ω) ≤ 2 := by decide
  have hv := hH.induced_of_cxPer (hw.of_le hk) hL isCompact_Icc
  have hr := (hw'.of_le hk).cxRPer hL isCompact_Icc
  have hv' := hH.induced hr hL
  obtain ⟨N, hb⟩ := hr.bdd 1 le_rfl
  have hF : CxRPer 0 L F' (Icc a b) :=
    ((hv.sub hv' hL).bil hr hL .lieTwo le_rfl le_rfl).neg hL
  have h : VorticityEquation ν v F' (w-w') (Icc a b) :=
    (he.difference he'
      (fun t ht => (hv.slice t ht).smooth) (fun t ht => (hv'.slice t ht).smooth)
      (fun t ht => (hw.slice t ht).smooth) (fun t ht => (hw'.slice t ht).smooth)).congr_F
        (fun _ _ => funext fun _ => by dsimp only; rw [sub_self, zero_sub]; rfl)
  suffices hh : EqOn (w-w') 0 (Icc a b) from fun _ ht => sub_eq_zero.mp (hh ht)
  refine eq_zero .lieTwo hL hn hn' hv (hw.sub hw') hF h (sub_eq_zero.mpr hi)
    (3 * (1 + ‖lieTwoCoeff 3 ℝ‖) * N * (bsPerC * max 1 L)) ?_
  intro t ht
  have heq : v t - v' t = biotSavart L (w t - w' t) := by
    rw [biotSavart_sub (hw.slice t ht).smooth.continuous (hw'.slice t ht).smooth.continuous (.inl hL)]
    exact add_sub_add_left_eq_sub _ _ (H t)
  unfold F'
  rw [perL2_neg, heq]
  exact feedback hL (((hw.sub hw').of_le hk).slice t ht) (hr.slice t ht) (hb t ht)

end

end Energy

namespace Euler

/-! ## Vanishing viscosity

Positive-viscosity selectors come from the separate parabolic theory.
To complete the API we need Euler, and in particular continuation.

Suppose an a priori bound for Euler solutions is given (just C¹).
Stop each viscous solution at a first exit in the same norm; we have
uniform high norms on the resulting intervals by energy estimates.
Pass to the limit by compactness to get an Euler solution, possibly on
a shorter interval; the latter case is impossible by the a priori bound.
-/

variable {a b L : ℝ} {k : ℕ}

lemma data_bound {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {v : ℝ → VF} {F : ℝ → R3 → E}
    (hv : CxRPer k L v (Icc a b)) (hF : CxRPer k L F (Icc a b)) (f : R3 → E) :
    ∃ B, 2 ≤ B ∧ L ≤ B ∧ L⁻¹ ≤ B ∧ bcNorm k f ≤ B ∧
      (∀ t ∈ Icc a b, bcNorm k (v t) ≤ B) ∧ (∀ t ∈ Icc a b, bcNorm k (F t) ≤ B) := by
  obtain ⟨M, hm⟩ := hv.bdd k le_rfl
  obtain ⟨N, hn⟩ := hF.bdd k le_rfl
  obtain ⟨B, h⟩ := exists_gt (max (max (max 2 L) (max L⁻¹ (bcNorm k f))) (max M N))
  have hB := h.le
  simp only [max_le_iff] at hB
  obtain ⟨⟨⟨hB, hL⟩, hi, hf⟩, hM, hN⟩ := hB
  exact ⟨B, hB, hL, hi, hf, fun t ht => (hm t ht).trans hM, fun t ht => (hn t ht).trans hN⟩

/-! ### Passive equations -/

section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [ProperSpace E]
  {S : (R3 → R3) → (R3 → E) → R3 → E}

theorem canonical (hS : IsTransport S) : UniqueReal (TransportEquation S) (trSelect S) := by
  intro a b L ν v F w f hL _ hn hv _ hw he hi
  refine eq_select hi fun t _ hs => ⟨⟨hw.mono hs, he.mono hs⟩, fun _ h' => ?_⟩
  exact Energy.unique_passive hS hL (.const ν) (fun _ _ => hn)
    ((hv.mono hs).of_le (by decide)) (hw.mono hs) h'.1 (he.mono hs) h'.2

theorem passive (hS : IsTransport S) :
    SolvesReal (TransportEquation S) (trSelect S) := by
  intro k hk a b L ν v F f hL hab hd hn hv hF hf
  have hk' : (2 : ℕ∞ω) ≤ k := by exact_mod_cast hk
  have hk6 : (k : ℕ∞ω) ≤ ↑(k+6 : ℕ) := Nat.cast_le.mpr (by omega)
  have hk1 : (↑(k+1 : ℕ) : ℕ∞ω) ≤ ↑(k+6 : ℕ) := Nat.cast_le.mpr (by omega)
  -- Viscous theory already gives this with no loss.
  have hpos μ (hp : 0 < μ) :=
    (visc_real hp).solve_tr hS hL hab (hk'.trans hk6) (by per_order) hv hF hf
  rcases hn.lt_or_eq with hn | rfl
  · exact ⟨(hpos ν hn).1.of_le hk6, (hpos ν hn).2⟩
  -- Hence approximate the inviscid equation on the full interval.
  obtain ⟨B, hB, hl, hl', bi, bv, bF⟩ := data_bound hv hF f
  obtain ⟨d, h⟩ := Energy.passive_energy hS (k+1)
  have hvv := vanishing (U := fun v _ => v) (S := fun c _ => c = b)
    hS hk hL (f := f) (hv.of_le hk1) (hF.of_le hk1)
    (isClosed_eq continuous_fst continuous_const) ⟨_, continuous_fst, fun _ _ => rfl⟩
    ((B * Real.exp B)^d * B)
  refine (hvv ?_).elim ?_
  · intro μ hp
    obtain ⟨hw, he⟩ := hpos μ hp.1
    have hi : trSelect S L (fun _ => μ) v F a f a = f := trSelect_initial _
    exact ⟨b, ⟨hab, le_rfl⟩, _, hw.of_le hk1, he, hi, rfl,
      h hL hab hd hp.1.le hB (one_le_two.trans hB) hl hl' (by positivity) hv hF hw he
        (by rw [hi]; exact bi) bv bF (fun t ht x =>
          (Energy.grad_le (hv.slice t ht) hL (by omega) x).trans (bv t ht))⟩
  · rintro c ⟨_, w, hw, he, hi, rfl⟩
    have eq := (canonical hS hL hab le_rfl (hv.of_le (hk'.trans hk6))
      (hF.of_le (hk'.trans hk6)) (hw.of_le hk') he hi).symm
    exact ⟨hw.congr eq, he.congr (eqOn_refl ..) (eqOn_refl ..) (eqOn_refl ..) eq⟩

end

/-! ### Euler chamber: selector -/

variable {H F v w : ℝ → VF} {f : VF}

lemma mild (hL : 0 < L) (hab : a ≤ b)
    (hv : CxRPer 2 L v (Icc a b)) (hF : CxRPer 2 L F (Icc a b))
    (hw : CxPer 2 L w (Icc a b)) :
    VorticityEquation (fun _ => 0) v F w (Icc a b) ↔
      MildVorticityEquation (fun _ => 0) v F w (Icc a b) := by
  let g t := -lieTwo (v t) (w t) + F t
  have hg : CxRPer (↑(0 : ℕ)) L g (Icc a b) :=
    ((hv.bil (hw.cxRPer hL isCompact_Icc) hL .lieTwo (by decide) (by decide)).neg hL).add
      (hF.of_le (by decide)) hL
  have hr x : BRCOn (g · x) (Icc a b) := by
    obtain ⟨_, hu, he⟩ := hg.exists_buc hL
    exact (hu.map (BUC.evalCLM ℝ x)).congr (fun _ ht => congrFun (he _ ht).symm x)
  simp only [VorticityEquation, TransportEquation, MildVorticityEquation,
    intervalIntegral.integral_zero, heat_zero, zero_smul, zero_sub]
  change HasDtR w g _ ↔ _
  constructor
  · intro h s hs t ht hst x
    have hi := Icc_subset_Icc hs.1 ht.2
    have he := ((h x).mono hi).integral_eq_sub hst (((hr x).mono hi).intervalIntegrable hst)
    exact (eq_add_of_sub_eq' he.symm)
  · intro h x
    have ha : a ∈ Icc a b := ⟨le_rfl, hab⟩
    exact ((HasDerivR.const (w a x) _).add
      ((hr x).cont.hasDerivR_integral ((hr x).intervalIntegrable hab))).congr
      (fun t ht => h a ha t ht ht.1 x) (fun _ _ => by simp)

lemma chamber_zero [KernelTheory] (hL : 0 < L) (hab : a ≤ b)
    (hH : CxRPer 2 L H (Icc a b)) (hF : CxRPer 2 L F (Icc a b))
    (hw : CxPer 2 L w (Icc a b))
    (he : VorticityEquation (fun _ => 0) (induced L H w) F w (Icc a b)) (hi : w a = f) :
    EqOn w (chamber L (fun _ => 0) H F a f) (Icc a b) := by
  have hm := (mild hL hab (hH.induced_of_cxPer hw hL isCompact_Icc) hF hw).mp he
  refine eq_select hi fun t ht hs => ⟨⟨hw.mono hs, hm.mono hs⟩, fun _ hu => ?_⟩
  exact Energy.unique_chamber hL (.const 0) (fun _ _ => le_rfl)
    ((hH.mono hs).of_le (by decide)) (hw.mono hs) hu.1 (he.mono hs)
    ((mild hL ht.1 ((hH.mono hs).induced_of_cxPer hu.1 hL isCompact_Icc)
      (hF.mono hs) hu.1).mpr hu.2)

/-! ### Stop, continue -/

lemma stop {P : ℝ → Prop} {g : ℝ → ℝ} {R : ℝ}
    (hab : a ≤ b) (ha : g a ≤ R)
    (hc : ∀ t ∈ Icc a b, P t → ContinuousOn g (Icc a t))
    (down : ∀ s t, s ≤ t → P t → P s)
    (up : (∀ t ∈ Icc a b, P t → g t ≤ R) → P b) :
    ∃ c ∈ Icc a b, P c ∧ (c = b ∨ g c = R) ∧ ∀ t ∈ Icc a c, g t ≤ R := by
  by_contra h
  have bound t (ht : t ∈ Icc a b) (hp : P t) : g t ≤ R := by
    refine (bootstrap_uIcc (b := t) ?_ ha ?_ t right_mem_uIcc).le
    · rw [uIcc_of_le ht.1]; exact hc _ ht hp
    rw [uIcc_of_le ht.1]
    intro s hs
    rw [uIcc_of_le hs.1]
    intro hb
    refine (hb s ⟨hs.1, le_rfl⟩).lt_of_ne fun he => ?_
    exact h ⟨s, Icc_subset_Icc_right ht.2 hs, down s t hs.2 hp, .inr he, hb⟩
  exact h ⟨b, ⟨hab, le_rfl⟩, up bound, .inl rfl, fun t ht =>
    bound t ht (down t b ht.2 (up bound))⟩

variable [KernelTheory] [ExistCore] [RealEnergyCore]

lemma stopped (hk : 2 ≤ k) (hL : 0 < L) (hab : a ≤ b) (hd : b-a ≤ 4)
    (hH : CxRPer (k+6 : ℕ) L H (Icc a b)) (hF : CxRPer (k+6 : ℕ) L F (Icc a b))
    (hf : SpatiallyPeriodic (k+6 : ℕ) L f) {R : ℝ} (hR : 1 ≤ R) (hi : bcNorm 1 f ≤ R) :
    ∃ c ∈ Icc a b, Regular k L (fun _ => 0) H F a f c ∧
      (c = b ∨ bcNorm 1 (chamber L (fun _ => 0) H F a f c) = R) := by
  obtain ⟨B, hB, hl, hl', bi, bH, bF⟩ := data_bound hH hF f
  obtain ⟨d, hd'⟩ := high_real (k+1)
  have hk' : (2 : ℕ∞ω) ≤ k := by exact_mod_cast hk
  have hk6 : (k : ℕ∞ω) ≤ ↑(k+6 : ℕ) := Nat.cast_le.mpr (by omega)
  have hk1 : (↑(k+1 : ℕ) : ℕ∞ω) ≤ ↑(k+6 : ℕ) := Nat.cast_le.mpr (by omega)
  have h2 := hk'.trans hk6
  have h1 := LE.le.trans (by decide : (1 : ℕ∞ω) ≤ 2) h2
  let G := max R (B + chamberBSC * L * R)
  have hG := le_max_left R (B + chamberBSC * L * R)
  have hcont : Continuous (fun u : BUC k R3 R3 => bcNorm 1 ⇑u) :=
    (BUC.orderCLM (E := R3) (F := R3) ℝ (by omega : 1 ≤ k)).continuous.norm
  -- Ask vanishing viscosity to find us an Euler solution with the same
  -- (closed) stopping condition. Convert to the canonical solution.
  have h := vanishing (U := fun v w => v + biotSavart L w) (S := fun c u => c = b ∨ bcNorm 1 u = R)
    .lieTwo hk hL (f := f) (hH.of_le hk1) (hF.of_le hk1)
    ((isClosed_eq continuous_fst continuous_const).union
      (isClosed_eq (hcont.comp continuous_snd) continuous_const))
    ⟨_, continuous_fst.add ((BUC.bsCLM hL).continuous.comp continuous_snd), fun _ _ => rfl⟩
    ((B * Real.exp G)^d)
  refine (h ?_).elim ?_
  swap
  · rintro c ⟨hc, w, hw, he, hi', hs⟩
    have e : VorticityEquation _ (induced L H w) _ w _ := he
    have hsub : Icc a c ⊆ Icc a b := Icc_subset_Icc_right hc.2
    have eq := (chamber_zero hL hc.1 ((hH.of_le h2).mono hsub)
      ((hF.of_le h2).mono hsub) (hw.of_le hk') e hi').symm
    refine ⟨c, hc, ⟨hw.congr eq, e.congr (eqOn_refl ..)
      (induced_congr L (eqOn_refl ..) eq) (eqOn_refl ..) eq⟩, ?_⟩
    rwa [eq ⟨hc.1, le_rfl⟩]
  -- For this: take viscous solutions stopped at first exit; high norms
  -- on the possibly shorter intervals are uniform.
  intro ν hn
  let w := chamber L (fun _ => ν) H F a f
  have iw : w a = f := chamber_initial
  let P := Regular (↑(k+6 : ℕ)) L (fun _ => ν) H F a f
  have hstop : ∃ c ∈ Icc a b, P c ∧ (c = b ∨ bcNorm 1 (w c) = R) ∧
      ∀ t ∈ Icc a c, bcNorm 1 (w t) ≤ R := by
    refine stop hab (iw.symm ▸ hi) ?_ (fun _ _ ht hr => hr.mono ht) ?_
    · intro t _ hr
      exact (hr.cx.of_le h1).continuousOn_bcNorm (k := 1) hL
    · intro ha
      exact regular_of_bound h2 (by per_order) hL hab (visc_real hn.1) hH hF hf R
        (fun t ht hr x =>
          (((hr.cx.of_le h1).slice t ⟨ht.1, le_rfl⟩).norm_le (k := 1) hL x).trans
            (ha t (Ico_subset_Icc_self ht) hr))
  obtain ⟨c, hc, hr, hs, hlow⟩ := hstop
  refine ⟨c, hc, w, hr.cx.of_le hk1, hr.eqn, iw, hs, ?_⟩
  have hw1 := hr.cx.of_le h1
  have hsub : Icc a c ⊆ Icc a b := Icc_subset_Icc_right hc.2
  refine hd' hL hc.1 ((sub_le_sub hc.2 le_rfl).trans hd) hn.1.le hB (hR.trans hG)
    hl hl' (hH.mono hsub) (hF.mono hsub) hr.cx hr.eqn (by rw [iw]; exact bi)
    (fun t ht => bH t (hsub ht)) (fun t ht => bF t (hsub ht))
    (fun t ht x => ((hw1.slice t ht).norm_le (k := 1) hL x).trans ((hlow t ht).trans hG)) ?_
  intro t ht x
  have hp := hH.slice t (hsub ht)
  have hp1 : SpatiallyPeriodic ↑(1 : ℕ) L (H t) := hp.of_le h1
  have hw : SpatiallyPeriodic ↑(1 : ℕ) L (w t) := hw1.slice t ht
  exact le_max_of_le_right ((Energy.grad_le (hp1.add (hw.biotSavart hL)) hL le_rfl x).trans
    ((hp1.bcNorm_add_le (hw.biotSavart hL) hL).trans (add_le_add
      ((hp.bcNorm_mono hL (by omega)).trans (bH t (hsub ht)))
      ((hw.bcNorm_biotSavart_le hL).trans (mul_le_mul_of_nonneg_left (hlow t ht)
        (mul_nonneg chamberBSC_pos.le hL.le))))))

public theorem existence : RealExistCore where
  regular_real {k} hk {a b L ν H F f} hL hab hd hn hH hF hf G ha := by
    have hk' : (2 : ℕ∞ω) ≤ k := by exact_mod_cast hk
    have hk6 : (k : ℕ∞ω) ≤ ↑(k+6 : ℕ) := Nat.cast_le.mpr (by omega)
    rcases hn.lt_or_eq with hn | rfl
    · have h1 := LE.le.trans (by decide : (1 : ℕ∞ω) ≤ 2) hk'
      exact regular_of_bound hk' (by per_order) hL hab (visc_real hn)
        (hH.of_le hk6) (hF.of_le hk6) (hf.of_le hk6)
        G (fun t ht hr x =>
          (((hr.cx.slice t ⟨ht.1, le_rfl⟩).of_le h1).norm_le
            (k := 1) hL x).trans (ha t (Ico_subset_Icc_self ht) hr))
    -- If threshold sufficiently high, the only way to stop is at b.
    obtain ⟨R, hR⟩ := exists_gt (max (max 1 (bcNorm 1 f)) G)
    rw [max_lt_iff, max_lt_iff] at hR
    obtain ⟨c, hc, hr, hs⟩ := stopped hk hL hab hd hH hF hf hR.1.1.le hR.1.2.le
    rcases hs with rfl | he
    · exact hr
    · exact (he.not_lt ((ha c hc hr).trans_lt hR.2)).elim
  eq_chamber_real hL hab hn hH hF hw he hi := by
    rcases hn.lt_or_eq with hn | rfl
    · exact eq_chamber hL hab (visc_real hn) hH hF hw he hi
    · exact chamber_zero hL hab hH hF hw he hi
  solve_vorts_real := passive .lieTwo
  eq_vorts_real := canonical .lieTwo
  solve_impulse_real := passive .lieOne
  eq_impulse_real := canonical .lieOne
  solve_passive_real := passive .advect
  eq_passive_real := canonical .advect

end Euler

namespace Energy


variable {a b L : ℝ} {ν : ℝ → ℝ} {k : ℕ}

lemma visc (h : Visc ν (Icc a b) ∨ ν = 0) :
    BRCOn ν (Icc a b) ∧ ∀ t ∈ Icc a b, 0 ≤ ν t := by
  rcases h with h | rfl
  · obtain ⟨_, hm, hb⟩ := h.pos
    exact ⟨h.brcOn, fun t ht => hm.le.trans (hb t ht)⟩
  · exact ⟨.const 0, fun _ _ => le_rfl⟩

lemma split [ExistCore] [RealExistCore] (hk : 2 ≤ k)
    {v F G w : ℝ → VF}
    (hL : 0 < L) (hab : a ≤ b) (hd : b-a ≤ 4) (hn : Visc ν (Icc a b) ∨ ν = 0)
    (hv : CxRPer (k+7 : ℕ) L v (Icc a b))
    (hG : CxRPer (k+7 : ℕ) L G (Icc a b)) (hw : CxPer (k+7 : ℕ) L w (Icc a b))
    (he : VorticityEquation ν v (fun t => F t + curl (G t)) w (Icc a b)) :
    ∃ p m : ℝ → VF, CxPer k L p (Icc a b) ∧ CxPer k L m (Icc a b) ∧
      VorticityEquation ν v F p (Icc a b) ∧ Impulses ν v G m (Icc a b) ∧
      p a = w a ∧ m a = 0 ∧ ∀ t ∈ Icc a b, w t = p t + curl (m t) := by
  let m := impulse L ν v G a 0
  have im : m a = 0 := impulse_initial
  have hk' : (2 : ℕ∞ω) ≤ k := by exact_mod_cast hk
  have hk1 : (k : ℕ∞ω) ≤ ↑(k+1 : ℕ) := Nat.cast_le.mpr (by omega)
  have hk7 : (↑(k+1 : ℕ) : ℕ∞ω) ≤ ↑(k+7 : ℕ) := Nat.cast_le.mpr (by omega)
  obtain ⟨hm, hem⟩ : CxPer (k+1 : ℕ) L m (Icc a b) ∧ Impulses ν v G m (Icc a b) := by
    rcases hn with hn | rfl
    · exact solve_impulse (hk'.trans hk1) (by per_order) hL hab hn
        (hv.of_le hk7) (hG.of_le hk7) .zero
    · exact solve_impulse_real (by omega) hL hab hd le_rfl hv hG .zero
  have hc : CxPer k L (fun t => curl (m t)) (Icc a b) := hm.lin hL .curl le_rfl
  refine ⟨fun t => w t - curl (m t), m, (hw.of_le (hk1.trans hk7)).sub hc, hm.of_le hk1, ?_, hem,
    by simp only [im, curl_op.zero, sub_zero], im, fun _ _ => (sub_add_cancel ..).symm⟩
  have hν := (visc hn).1
  have h2 := hk'.trans (hk1.trans hk7)
  have h1 := LE.le.trans (by decide : (1 : ℕ∞ω) ≤ 2) h2
  have hc' := Impulses.curl hL hν (hv.of_le h2)
    (hG.of_le h1) (hm.of_le (by exact_mod_cast Nat.succ_le_succ hk)) hem
  exact (he.sub hc'
    (fun t ht => (hw.slice t ht).smooth.of_le h2)
    (fun t ht => (hc.slice t ht).smooth.of_le hk')).congr_F
      (fun _ _ => (add_sub_cancel_right ..).symm)

section
variable [KernelTheory] {R : ℝ}

/-- Cost to feed the velocity back. Crucially the coefficient of
`M` (the impulse budget) has no lengthscale losses. -/
lemma velocity {v w p m : VF} {Q P M : ℝ}
    (hL : 0 < L) (hR : 0 ≤ R)
    (hv : SpatiallyPeriodic k L v) (hp : SpatiallyPeriodic (k+1) L p)
      (hm : SpatiallyPeriodic (k+1) L m)
    (he : w = p + curl m)
    (bq : Budget k L R (v - biotSavart L w) Q)
    (bp : Budget k L R p P) (bm : Budget k L R m M)
    (hM : Q + bsPerC * L * P ≤ M) :
    Budget k L R v ((1 + bsPerC) * M) := by
  subst w
  have bp := bp.biotSavart hp hL
  have hp := hp.of_le (le_self_add (b := 1))
  have hc : SpatiallyPeriodic k L (curl m) := hm.lin hL .curl le_rfl
  have sp := (hp.biotSavart hL).smooth
  have sc := (hc.biotSavart hL).smooth
  have e : v = (v - biotSavart L (p + curl m)) + (biotSavart L p + biotSavart L (curl m)) := by
    rw [biotSavart_add hp.smooth.continuous hc.smooth.continuous (.inl hL), sub_add_cancel]
  rw [e]
  exact (bq.add (bp.add (bm.biotSavart_curl hm hL) sp sc)
    (hv.smooth.sub ((hp.add hc).biotSavart hL).smooth) (sp.add sc)).mono hR (by
      rw [← add_assoc, add_mul, one_mul]
      gcongr)

end

public theorem var_pair [KernelTheory] [RealExistCore] [ExistCore] :
    VarPairTheory where
  linear k := by
    -- Output order k. Estimate both pieces in L² through j for Sobolev + curl.
    -- Both need d derivatives then (differentiate equation); start with n
    -- derivatives to absorb losses in passive existence.
    let j := k+3
    let d := j+2
    let n := d+7
    obtain ⟨c₁, h₁⟩ := passive_budget .lieTwo j
    let X := (crossCLM ℝ).flip
    let Z := 2^j * ‖X‖ * (1 + bsPerC)
    have hD : 1 ≤ max 1 Z := le_max_left ..
    obtain ⟨c₂, h₂⟩ := budget_engine .lieOne j 4 hD
    costs c =>
      intro a b L ν B G A v₀ w₀ v F w hL hab hd hn hB hG hl hl' hA hv₀ hw₀ hv hF hw he hdiv
        hbv hbw hlg hlw hi hbF hq t ht
      have hj : j ≤ d := by omega
      have hj' : j < n := by omega
      have hjd : (j : ℕ∞ω)+2 ≤ d := le_rfl
      have hjn : (j : ℕ∞ω) ≤ n := Nat.cast_le.mpr hj'.le
      -- Split the variation.
      let S t x := cross (v t x) (w₀ t x)
      have hs : CxRPer n L S (Icc a b) := hv.bil0 hw₀ hL .cross
      have he' : VorticityEquation ν v₀ (fun t => F t + curl (S t)) w (Icc a b) := by
        refine he.trEq.congr_F (fun t ht => funext fun x => ?_)
        have hk : (n : ℕ∞ω) ≠ 0 := by exact_mod_cast show n ≠ 0 by omega
        dsimp only [Pi.add_apply, Pi.sub_apply]
        rw [sub_eq_add_neg,
          neg_lieTwo_of_coordDivergence_zero ((hv.slice t ht).smooth.differentiable hk x)
            ((hw₀.slice t ht).smooth.differentiable hk x) (congrFun (hdiv t ht) x)]
      obtain ⟨p, m, hp, hm, hep, hem, ip, im, heq⟩ := split (k := d) (by omega) hL hab hd hn
        hv₀ hs hw he'
      obtain ⟨hn, hn'⟩ := visc hn
      let R : ℝ := (j+1).factorial * B
      have s : Scale j B L R := ⟨hB, hL, hl, hl', le_rfl⟩
      -- Propagate p at cost exp(O(G))*B²*A.
      have bp := h₁ s hd hG hj' hn hn' hv₀ (hp.of_le hjd) hF hep.trEq hlg
        (ip.symm ▸ hw.slice _ (left_mem_Icc.mpr hab)) (by rwa [ip]) hbv hbF
      have hb : B ≤ B*G := le_mul_of_one_le_right (by positivity) hG
      have hj1 : (j : ℕ∞ω)+1 ≤ n := by exact_mod_cast hj'
      -- Propagate m, with velocity feedback.
      let M₀ := B^2*A + bsPerC * L * (Real.exp G ^ c₁ * (B^2*A))
      have g := zero_le_one.trans hG
      have bm : Budget j L R (m t) (Real.exp G ^ c₂ * M₀) := by
        refine h₂ hL hd s.Rpos hG hn hn' (hv₀.of_le hj1) (hm.of_le hjd) (hs.of_le hjn)
          hem.trEq hlg ?_ ?_ t ht
        · intro is _
          rw [im, iteratedPartialDeriv_zero, perL2_zero]
          exact mul_nonneg (pow_nonneg s.Rpos.le _) (add_nonneg (mul_nonneg (sq_nonneg _) hA)
            (mul_nonneg (mul_nonneg bsPerC_pos.le hL.le) (bp t ht).nonneg))
        · intro t ht M hM bm
          have hj1' : (j : ℕ∞ω)+1 ≤ d := add_le_add le_rfl (by decide : (1 : ℕ∞ω) ≤ 2)
          have hv' := (hv.slice t ht).of_le hjn
          constructor
          · have pv := (s.peaks (hv₀.slice t ht) hj' ((hbv t ht).trans hb)).2 (hlg t ht)
            exact (bm.pair ((hm.slice t ht).smooth.of_le (Nat.cast_le.mpr hj)) pv).mono
              s.Rpos.le (mul_le_mul_of_nonneg_right (le_mul_of_one_le_left g hD) bm.nonneg)
          · have bv := velocity hL s.Rpos.le hv' ((hp.slice t ht).of_le hj1')
              ((hm.slice t ht).of_le hj1') (heq t ht)
              (s.budgets ((hv.slice t ht).sub ((hw.slice t ht).biotSavart hL)) hj' (hq t ht)).1
              (bp t ht) bm hM
            have pw := (s.peaks (hw₀.slice t ht) hj' ((hbw t ht).trans hb)).1 (hlw t ht)
            refine (pw.bilin bv ((hw₀.slice t ht).smooth.of_le hjn) hv'.smooth X).mono s.Rpos.le ?_
            calc
              _ = Z * G * M := by unfold Z; ring
              _ ≤ _ := mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right (le_max_right ..) g) bm.nonneg
      -- Return to pointwise derivative bounds.
      rw [heq t ht]
      apply ((((bp t ht).jetNorm (j := k) s (hp.slice t ht) hj (by omega)).add
        ((bm.jetNorm s (hm.slice t ht) hj le_rfl).curl one_pos)).sup_le univ_nonempty).trans
      obtain ⟨hP, hPB, hPE⟩ := poly hB hG
      unfold R M₀
      cost [hl, hPB, hPE]

end Energy

public theorem realTheory [RealExistCore] [RealEnergyCore] [VarPairTheory] :
    RealTheory where

end Vorticity.Chamber

end

end OAI.Analysis.IncompressibleFlow
