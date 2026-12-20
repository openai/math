module

public import OAI.NumberTheory.BSD.C08.Scale.API
public import OAI.NumberTheory.BSD.C08.Sections.Defs
public import OAI.NumberTheory.BSD.C08.Core.API
public import OAI.NumberTheory.BSD.C08.Cross
public import OAI.NumberTheory.BSD.C08.Gain.Focus
public import OAI.NumberTheory.BSD.C09.Mask.Hardening
import OAI.NumberTheory.BSD.C08.Scale.Cylinder
import OAI.NumberTheory.BSD.C08.Scale.Fine
import OAI.NumberTheory.BSD.Prob.Degree.Limits
import OAI.NumberTheory.BSD.Prob.Degree.Ops
import OAI.NumberTheory.BSD.Prob.Penalty.EndpointClosed
import OAI.NumberTheory.BSD.Cat.Grid.CutFlat
import OAI.NumberTheory.BSD.C03.Slope.Law
import OAI.NumberTheory.BSD.Prob.Law.Basic
import OAI.NumberTheory.BSD.Prob.Degree.Law
import OAI.NumberTheory.RankCircuits.Cash

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.BSD

namespace ScaleProof

open HeckeWeil.AR Filter Topology

/-! ## Plain degree scaling

Pressure will be compared *after* scaling translated degrees by
the inverse frequency. With that normalization, unpenalized
callOn is known to be invariant. This recovers degrees too,
by endpoint behavior and upper semicontinuity.
-/

lemma recovery
    {L M : Type*} [RankLat L] [RankLat M] {D : Degree L} {E : Degree M}
    (hD : D.Closed) (hE : E.Closed) {x : L} {y : M}
    (hl : len x = len y) (hc : ∀ t, D.callOn x t = E.callOn y t) :
    (D.reg x ↔ E.reg y) ∧ D.d x = E.d y := by
  have h (s : ℝ) : D.reg x ∧ s ≤ D.d x ↔ E.reg y ∧ s ≤ E.d y := by
    rw [← D.coe_le_extd, ← E.coe_le_extd, hD.coe_le_extd_iff, hE.coe_le_extd_iff]
    simp only [hl, hc]
  have hr : D.reg x ↔ E.reg y :=
    ⟨fun r => ((h _).mp ⟨r, le_rfl⟩).1, fun r => ((h _).mpr ⟨r, le_rfl⟩).1⟩
  refine ⟨hr, ?_⟩
  by_cases hx : D.reg x
  · exact le_antisymm ((h _).mp ⟨hx, le_rfl⟩).2 ((h _).mpr ⟨hr.mp hx, le_rfl⟩).2
  · rw [D.d_eq_zero hx, E.d_eq_zero (mt hr.mpr hx)]

variable {A : AC} [A.Tensor] [A.Ambient] {pr : Set Nat.Primes}
  {V : PlaceEnv A pr} {G : PhaseGroup} {R : Rot V G}
  {B C : A.Bundle} {X U : B.Cut}

lemma price_cyl (hC : C.Neutral) (rC : C.rank = 1) (X : B.Cut) :
    (B ⊗ᵦ C).price (X ⊗ₛ ⊤) = B.price X :=
  (recovery (x := X ⊗ₛ ⊤) (y := X) (B ⊗ᵦ C).closed_D B.closed_D
    (by rw [ShaFiniteness.Stage.Obj.Cut.len_tens_top, (show C.fiber.vol = 1 from rC), mul_one])
    (fun t => (AC.Bundle.callOn_tens_top X hC t).trans (by rw [rC, one_mul]))).2

lemma triangle {u v x y c k h m : ℝ}
    (h₁ : |u - x| ≤ h * k)
    (h₂ : |v - y| ≤ h * k)
    (h₃ : |x - y| ≤ 2 * m * k)
    (hc : c = h + m) :
    |u - v| ≤ 2 * c * k := by
  calc
    _ ≤ |u - x| + (|x - y| + |y - v|) :=
        (abs_sub_le ..).trans (add_le_add le_rfl (abs_sub_le ..))
    _ ≤ h * k + (2 * m * k + h * k) := by
        rw [abs_sub_comm y]
        exact add_le_add h₁ (add_le_add h₃ h₂)
    _ = _ := by rw [hc]; ring

variable [GammaTheory]

lemma callOn [R.Rich] (hX : R.Core B X) (z : Z G) (t : ℝ) :
    (B.D.scale z.freq⁻¹).callOn (R.tr B X z) t = B.D.callOn X t := by
  rw [Degree.callOn_scale _ _ (inv_pos.mpr z.freq_pos), div_inv_eq_mul, mul_comm t,
    hX.callOn_tr, inv_mul_cancel_left₀ z.freq_pos.ne']

variable [CoreAPI]

section
variable [R.Rich]

lemma rec_tr (hX : R.Core B X) (z : Z G) :
    (B.Good (R.tr B X z) ↔ B.Good X) ∧
      (B.D.scale z.freq⁻¹).d (R.tr B X z) = B.price X :=
  recovery (B.closed_D.scale (inv_pos.mpr z.freq_pos)) B.closed_D (hX.len_tr z)
    (callOn hX z)

lemma price_tr (hX : R.Core B X) (z : Z G) :
    B.price (R.tr B X z) = z.freq * B.price X := by
  rw [← (rec_tr hX z).2, B.D.d_scale (inv_nonneg.mpr z.freq_pos.le),
    mul_inv_cancel_left₀ z.freq_pos.ne']; rfl

lemma code_tr (hX : R.Code B X) (z : Z G) : R.Code B (R.tr B X z) :=
  ⟨(rec_tr hX.core z).1.mpr hX.good, hX.core.tr z⟩

end

variable [Kernel.FocusAPI] [KernelCrossAPI]

/-! ## Auxiliary cuts

Focus F at 1 has arbitrarily small mass with mass/comass close to 1.
Take a cheap one and translate to arrange comass b.
-/

lemma cell {T : Kernel A G} (hT : T.Good R)
    {w b ε : ℝ} (hw : T.rho * w = 1) (hb : 0 < b) (hε : 0 < ε) :
    ∃ P : Profile G, P.Lsc ∧ P.mass < w ∧ P.comass = b ∧
      R.Code (T.tape w) (T.K w P) ∧
      1 - ε < len (T.K w P) ∧
      -b - ε < (T.tape w).price (T.K w P) ∧
      (T.tape w).D.callOn (T.K w P) (-b) = 0 ∧
      ∃ δ F z, 0 < δ ∧ T.Focus F 1 δ ∧ P = F.tr z := by
  have := hT.rich
  have := hT.focus_neBot 1
  have hr := hT.rho_pos
  have hw0 : 0 < w := by cash only [hw, hr]
  let c := ε / (2 * T.rho * b)
  have hc : 0 < c := by unfold c; positivity
  have hratio : ∀ᶠ F in T.focus 1, 1/2 < F.comass / F.mass :=
    (T.focus_ratio 1).eventually (lt_mem_nhds (by rw [Z.freq_one]; norm_num))
  have aux {q : Prop} (h : ∀ᶠ _ in T.focus 1, q) : q := h.exists.choose_spec
  apply aux
  filter_upwards [hT.focus_eventually 1 hw0, T.focus_good 1 hw0,
    hT.focus_cost 1 hw0 hc, T.focus_small 1 (div_pos hε hr), hratio,
    T.focus_comass_pos 1] with F hf hg hcost hsmall hm hpos
  let z : Z G := Z.e (Real.log (b / F.comass))
  have hz : z.freq * F.comass = b := by
    rw [Z.freq_e, Real.exp_log (div_pos hb hpos), div_mul_cancel₀ _ hpos.ne']
  have hb' : (F.tr z).comass = b := (F.comass_tr z).trans hz
  refine ⟨F.tr z, hf.lsc.tr z, by simpa using hf.small, hb', ?_, ?_, ?_, ?_, w, F, z, hw0, hf, rfl⟩
  · rw [← hT.tr_K]
    exact code_tr ⟨hg, hT.core_K w F⟩ _
  · rw [hT.rank_K, F.mass_tr, max_eq_left (sub_nonneg.mpr hf.small.le), mul_sub, hw]
    exact sub_lt_sub_left ((lt_div_iff₀' hr).mp hsmall) _
  · rw [← hT.tr_K, price_tr (hT.core_K w F)]
    apply lt_of_lt_of_le _ (mul_le_mul_of_nonneg_left hcost z.freq_nonneg)
    rw [mul_add, ← mul_assoc T.rho w, hw, one_mul, mul_neg, mul_add, hz]
    have hm' : F.mass < 2 * F.comass := by cash only [hm, hf.pos]
    have : z.freq * (T.rho * (c * F.mass)) < ε := calc
      _ < z.freq * (T.rho * (c * (2 * F.comass))) := by
          have := z.freq_pos
          gcongr
      _ = c * (2 * T.rho * (z.freq * F.comass)) := by ring
      _ = ε := by rw [hz]; exact div_mul_cancel₀ _ (by positivity)
    cash only [this]
  · rw [← hb']
    exact hT.call_K w (hf.lsc.tr z)

lemma cells (R : Rot V G) [R.Rich] :
    ∃ C : A.Bundle, C.Neutral ∧ C.rank = 1 ∧
      ∀ b, 0 < b → ∀ ε, 0 < ε → ∃ J, R.Code C J ∧
        1 - ε < len J ∧ -b - ε < C.price J ∧ C.D.callOn J (-b) = 0 := by
  obtain ⟨T, hT⟩ := Rot.Rich.kernel (R := R)
  have hw : T.rho * T.rho⁻¹ = 1 := mul_inv_cancel₀ hT.rho_pos.ne'
  refine ⟨_, hT.neutral T.rho⁻¹, ?_, ?_⟩
  · rwa [hT.rank, max_eq_left (inv_nonneg.mpr hT.rho_pos.le)]
  intro b hb ε hε
  obtain ⟨P, _, _, _, hJ, hl, hp, hc, _⟩ := cell hT hw hb hε
  exact ⟨_, hJ, hl, hp, hc⟩

lemma exists_thin [R.Rich] {h : ℝ} (hh : 0 < h) :
    ∃ C J, R.Code C J ∧ C.rank = 1 ∧
      ∀ z : Z G, (C.D.scale z.freq⁻¹).Thin (R.tr C J z) h := by
  obtain ⟨C, _, rC, H⟩ := cells R
  obtain ⟨J, hJ, hl, hp, hc⟩ := H h hh (h ^ 2) (pow_pos hh _)
  refine ⟨C, J, hJ, rC, fun z => ⟨(code_tr hJ z).good, ?_, ?_, ?_⟩⟩
  · rw [hJ.core.len_tr]; exact hl.le
  · rw [(rec_tr hJ.core z).2]; cash only [hp]
  · exact (callOn hJ.core z _).trans hc

lemma aux (R : Rot V G) [R.Rich] :
    ∃ C : A.Bundle, C.Neutral ∧ C.rank = 1 ∧
      ∀ (b : ℝ), 0 < b → ∀ (ε : ℝ), 0 < ε →
      ∃ J : C.Cut, R.Code C J ∧ 1 - len J < ε ∧ ((C.D.lawOn J).shift b).absMean < ε := by
  obtain ⟨C, hC, rC, H⟩ := cells R
  refine ⟨C, hC, rC, ?_⟩
  intro b hb ε hε
  let δ := ε / (b+1)
  have hδ : 0 < δ := by unfold δ; positivity
  have hd : δ * (b+1) = ε := div_mul_cancel₀ _ (by positivity)
  obtain ⟨J, hJ, hl, hp, hc⟩ := H b hb δ hδ
  refine ⟨J, hJ, by cash only [hl, hd, hb, hδ], ?_⟩
  rw [Law.absMean_eq, Law.put_eq, zero_mul, Law.call_shift, zero_sub, Law.mean_shift,
    C.closed_D.call_lawOn hJ.good, C.closed_D.mean_lawOn hJ.good,
    C.closed_D.mass_lawOn hJ.good, AC.Bundle.d_D, hc]
  cash only [hp, hl, hd, hb]

/-! ## Hardening

For smooth pressure on the subcuts of any code, one hardening step applies
simultaneously to *all* translates in normalized units. Use an auxiliary thin
cut from exists_cell; choose precision h² for a step of positive weight h.
Translated it remains thin by plain scaling already proved.

Iterating on the list of penalties gives any-pair variation bounded linearly
in total weight and inverse smoothing count.
-/

open Hardening (K)

variable [R.Rich]

def smooth (R : Rot V G) (B : A.Bundle) (X : B.Cut)
    (n : ℕ) (t : ℝ) (p : Penalty B.Cut) (z : Z G) : ℝ :=
  (B.D.scale z.freq⁻¹).smoothPressure (R.tr B X z) n t (p.push (R.tr B · z))

variable [Hardening.API] {n : ℕ} {t M : ℝ}

lemma variation (hn : 0 < n) (ht : t + 1 ≤ M) (z z' : Z G) (B : A.Bundle) (p : Penalty B.Cut) :
    ∀ (X : B.Cut), R.Code B X → B.rank ≤ M → p.Fine (1 / (n : ℝ)^2) →
      (∀ W ∈ p, R.Code B W ∧ -B.price W ≤ M) →
      |smooth R B X n t p z - smooth R B X n t p z'| ≤
        2 * p.mass * (K M / n) := by
  induction B, p using Penalty.induction_push with
  | zero B =>
    intro X hX _ _ _
    have hs (z : Z G) :
        smooth R B X n t 0 z = Hardening.smooth n t (fun x => B.D.callOn X (-x)) := by
      unfold smooth Degree.smoothPressure
      refine Hardening.smooth_congr _ _ (fun x => ?_)
      rw [Penalty.zero_push, Degree.pressureBetween_zero]
      exact callOn hX.core z _
    rw [hs, hs]; simp
  | cons B h hh U p ih =>
    intro X hX rB hf hu
    rw [Penalty.fine_add, Penalty.fine_one hh] at hf
    simp only [Penalty.mem_add, Penalty.mem_one] at hu
    obtain ⟨hU, bU⟩ := hu U (.inl rfl)
    obtain ⟨C, J, hJ, rC, hthin⟩ := exists_thin (R := R) hf.1.1
    have hT := R.code_top hJ.neutral
    let cyl : B.Cut → (B ⊗ᵦ C).Cut := fun W => W ⊗ₛ ⊤
    let Y := cyl X ⊓ U.cross J
    -- The next domain Y and residual penalty p.push cyl are built at the
    -- identity. They translate correctly because of the code conditions.
    have step (z : Z G) :
        |smooth R B X n t (Penalty.one h U + p) z -
          smooth R (B ⊗ᵦ C) Y n t (p.push cyl) z| ≤ h * (K M / n) := by
      have tr_cyl {W} (hW : R.Code B W) :
          R.tr (B ⊗ᵦ C) (cyl W) z = cyl (R.tr B W z) := by
        rw [hW.core.tr_tens hT.core, R.tr_top hJ.neutral]
      have push :
          (p.push cyl).push (R.tr (B ⊗ᵦ C) · z) = (p.push (R.tr B · z)).push cyl := by
        rw [Penalty.push_push, Penalty.push_push]
        exact p.push_congr (fun W hW => tr_cyl (hu W (.inr hW)).1)
      unfold smooth
      rw [Penalty.add_push, Penalty.one_push, push,
        (hX.tens hT).core.tr_inf (hU.cross hJ).core, tr_cyl hX, hU.core.tr_cross hJ.core]
      have hNB : B.D.Neutral := (AC.Bundle.neutral_D B).mpr hX.neutral
      exact Hardening.API.step _ (inv_pos.mpr z.freq_pos) hJ.neutral rC
        (code_tr hX z).good (code_tr hU z).good (hthin z) hn hh hf.1.2 rB
        (by rw [(hNB.scale _).call_zero]; exact B.rank_nonneg.trans rB)
        (by rw [(rec_tr hU.core z).2]; exact bU)
        ht
    refine triangle (step z) (step z') (ih (B ⊗ᵦ C) cyl Y
      ((hX.tens hT).inf (hU.cross hJ))
      (by simpa [rC] using rB)
      (hf.2.push cyl) ?_) (by simp [max_eq_left hh])
    · intro _ hW'
      obtain ⟨W, hW, rfl⟩ := (Penalty.mem_push ..).mp hW'
      obtain ⟨hW, bW⟩ := hu W (.inr hW)
      refine ⟨hW.tens hT, ?_⟩
      rwa [price_cyl hJ.neutral rC]

/-! ## Removing smoothing and passing to intervals -/

lemma pressure_tr
    (hB : B.Neutral) (p : Penalty B.Cut) (hp : ∀ W ∈ p, R.Code B W)
    (z : Z G) (t : ℝ) :
    (B.D.scale z.freq⁻¹).pressure t (p.push (R.tr B · z)) = B.D.pressure t p := by
  obtain ⟨M, hM⟩ := (((p.finite_mem.image (fun W => -B.price W)).insert (t+1)).insert B.rank).bddAbove
  let P (z : Z G) := (B.D.scale z.freq⁻¹).pressure t (p.push (R.tr B · z))
  have h1 : P 1 = B.D.pressure t p := by simp [P]
  rw [← h1, ← sub_eq_zero, ← abs_eq_zero]
  apply le_antisymm _ (abs_nonneg _)
  have htend : Tendsto (fun n : ℕ => (2 * p.mass * K M + 2 * B.rank) / n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  apply ge_of_tendsto htend
  filter_upwards [eventually_gt_atTop 0] with n hn
  -- Now subdivide exactly to apply variation at this n. Targets stay
  -- within the same price bound since we introduce no new targets.
  obtain ⟨q, hf, hm, hs⟩ := p.exists_fine (show 0 < 1 / (n : ℝ)^2 from by positivity)
  let S := smooth R B ⊤ n t q
  have close (z : Z G) : |P z - S z| ≤ B.rank / n := by
    have e : P z = (B.D.scale z.freq⁻¹).pressure t (q.push (R.tr B · z)) := by
      unfold P Degree.pressure
      rw [(B.D.scale z.freq⁻¹).penalize_congr (q := q.push _) (by
        intro _ _; rw [Penalty.cost, Penalty.cost, Penalty.push_sum, Penalty.push_sum, hs])]
    unfold S smooth
    rw [R.tr_top hB, e]
    exact (B.D.scale _).smoothPressure_bound ⊤ hn _ _
  calc
    |P z - P 1| ≤ |P z - S z| + (|S z - S 1| + |S 1 - P 1|) :=
        (abs_sub_le ..).trans (add_le_add le_rfl (abs_sub_le ..))
    _ ≤ B.rank / n + (2 * q.mass * (K M / n) + B.rank / n) := by
        rw [abs_sub_comm _ (P 1)]
        refine add_le_add (close z) (add_le_add ?_ (close 1))
        exact variation hn (hM (.inr (.inl rfl))) z 1 B q ⊤ (R.code_top hB)
          (hM (.inl rfl)) hf
          (fun W hW => ⟨hp W (hm W hW), hM (.inr (.inr ⟨W, hm W hW, rfl⟩))⟩)
    _ = _ := by rw [show q.mass = p.mass from hs _]; ring

-- Endpoint testing only adds penalty targets that are codes.
lemma pressureBetween_tr (hX : R.Code B X) (hU : R.Code B U) (hle : X ≤ U)
    (p : Penalty B.Cut) (hp : ∀ W ∈ p, R.Code B W) (z : Z G) (t : ℝ) :
    (B.D.scale z.freq⁻¹).pressureBetween (R.tr B X z) (R.tr B U z) t (p.push (R.tr B · z)) =
      B.D.pressureBetween X U t p := by
  rw [← B.closed_D.pairLimit_pressure hX.good hle,
    ← (B.closed_D.scale (inv_pos.mpr z.freq_pos)).pairLimit_pressure (code_tr hX z).good
      ((hX.core.tr_le_tr hU.core z).mpr hle)]
  unfold pairLimit
  congr 1
  funext r
  have h (Y : B.Cut) (hY : R.Code B Y) :=
    pressure_tr (R := R) hX.neutral (pairPen p X Y r)
      (by
        intro W hW
        rcases (mem_pairPen ..).mp hW with h | rfl | rfl
        · exact hp W h
        · exact hX
        · exact hY) z (t+r)
  simp only [push_pairPen] at h
  unfold pairApprox
  rw [h U hU, h X hX]

lemma penalized_tr (hX : R.Code B X) (hU : R.Code B U) (hle : X ≤ U)
    (p : Penalty B.Cut) (hp : ∀ W ∈ p, R.Code B W) (z : Z G) (t : ℝ) :
    (B.D.penalize ((p.push (R.tr B · z)).scale z.freq)).callBetween
          (R.tr B X z) (R.tr B U z) (z.freq * t) =
      z.freq * (B.D.penalize p).callBetween X U t := by
  have h := (B.D.scale z.freq⁻¹).pressureBetween_scale (code_tr hX z).good
    ((hX.core.tr_le_tr hU.core z).mpr hle) z.freq_pos.le (-t) (p.push (R.tr B · z))
  rw [pressureBetween_tr hX hU hle p hp,
    Degree.scale_scale _ z.freq_pos.le, mul_inv_cancel₀ z.freq_pos.ne', Degree.scale_one] at h
  simpa only [Degree.pressureBetween, mul_neg, neg_neg] using h

lemma law_tr (hX : R.Code B X) (hU : R.Code B U) (hle : X ≤ U) (z : Z G) :
    B.D.lawBetween (R.tr B X z) (R.tr B U z) = (B.D.lawBetween X U).scale z.freq := by
  apply Law.ext_call
  intro t
  rw [Law.call_scale _ z.freq_pos,
    B.closed_D.call_lawBetween hX.good hle hU.good,
    B.closed_D.call_lawBetween (code_tr hX z).good ((hX.core.tr_le_tr hU.core z).mpr hle)
      (code_tr hU z).good]
  simpa [mul_div_cancel₀ _ z.freq_pos.ne'] using
    penalized_tr hX hU hle 0 (by simp) z (t / z.freq)

end ScaleProof

open ScaleProof

public theorem scaleAPI [CoreAPI] [GammaTheory] [Kernel.FocusAPI] [KernelCrossAPI]
    [Hardening.API] : ScaleAPI where
  good_tr_iff h z := (rec_tr h z).1
  price_tr := price_tr
  tr := code_tr
  penalized_tr := penalized_tr
  lawBetween_tr := law_tr
  exists_cell := cell
  exists_aux := aux

end OAI.NumberTheory.BSD
