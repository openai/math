module

public import OAI.Analysis.IncompressibleFlow.Vorticity.ParabolicDuhamel
public import OAI.Analysis.Volterra.Continuation
public import OAI.Analysis.IncompressibleFlow.Vorticity.Equations

open OAI.Analysis.Calculus.JetBounds OAI.Analysis.Calculus.RightDerivative
open OAI.Analysis.Fourier.RectangularTorus OAI.Analysis.HeatKernel
open OAI.Analysis.PotentialTheory.BiotSavart OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

namespace OAI.Analysis.IncompressibleFlow

@[expose] public noncomputable section

open Filter Set _root_.MeasureTheory
open scoped Topology Real ContDiff NormEstimates.FastNormed FastVector

namespace Vorticity.Chamber

open scoped FastVorticity
/-! ## Volterra on BUC -/

section
open Volterra

variable {𝕜 : Type} [RCLike 𝕜] {ν : ℝ → 𝕜} {a b s t : ℝ}
variable {d : ℕ} {E : Type} [NormedAddCommGroup E]
  [NormedSpace ℝ E] [NormedSpace 𝕜 E]
variable {n : ℕ} {L : ℝ}

theorem heat_shift (z : 𝕜) (f : V d → E) (p x : V d) :
    heat z (fun y => f (p+y)) x = heat z f (p+x) := by
  unfold heat
  split
  · rfl
  · simp only [convolution, add_sub_assoc]

/-- A reaction term `N` lifted to BUC and satisfying Volterra conditions. -/
structure Setup (L a b : ℝ) (ν : ℝ → 𝕜) (N : ℝ → (V d → E) → V d → E)
    (Nb : ℝ → BUC (n+1) (V d) E → BUC n (V d) E) : Prop where
  hL : 0 < L
  hab : a ≤ b
  visc : Diffusive ν (Icc a b)
  nonlin : NonlinOn a b Nb
  coe : ∀ t ∈ Icc a b, ∀ g, ⇑(Nb t g) = N t g
  shift : ∀ t ∈ Icc a b, ∀ (i : Fin d) g x,
    N t (fun y => g (L • unitVec i + y)) x = N t g (L • unitVec i + x)

abbrev SolvesBUC (a b : ℝ) (ν : ℝ → 𝕜) (Nb : ℝ → BUC (n+1) (V d) E → BUC n (V d) E)
    (f : BUC (n+1) (V d) E) (U : ℝ → BUC (n+1) (V d) E) : Prop :=
  Solves a b (kernel ν n (n+1)) Nb (fun t => prop ν _ _ t a f) U

variable {N : ℝ → (V d → E) → (V d → E)} {Nb : ℝ → BUC (n+1) (V d) E → BUC n (V d) E}
variable {U : ℝ → BUC (n+1) (V d) E} {u : ℝ → (V d → E)} {f : BUC (n+1) (V d) E}

namespace Setup

variable (h : Setup L a b ν N Nb)
include h

section
omit [NormedSpace 𝕜 E]

theorem mono (ht : t ∈ Icc a b) : Setup L a t ν N Nb :=
  have hs := Icc_subset_Icc (le_refl a) ht.2
  ⟨h.hL, ht.1, h.visc.mono hs, h.nonlin.mono le_rfl ht.2,
    fun _ hr => h.coe _ (hs hr), fun _ hr => h.shift _ (hs hr)⟩

theorem histOn (hc : Traj a b U) : HistOn (fun t => Nb t (U t)) (Icc a b) where
  meas := (h.nonlin.comp hc).1
  bdd := (h.nonlin.comp hc).2.imp (fun _ hb _ ht => hb ht)

end

variable [CompleteSpace E]

theorem kernelOn :
    ∃ M, KernelOn a b M (-(1/2)) (kernel (d := d) (E := E) ν n (n+1)) :=
  h.visc.kernelOn d E h.hab (.inr rfl)

theorem solves_iff :
    SolvesBUC a b ν Nb f U ↔
      ContinuousOn U (Icc a b) ∧ U a = f ∧
      Duhamel ν (fun t => N t (U t)) (fun t => ⇑(U t)) (Icc a b) := by
  have hcoe : EqOn (fun t => ⇑(Nb t (U t))) (fun t => N t (U t)) (Icc a b) :=
    fun _ ht => h.coe _ ht _
  constructor
  · intro he
    obtain ⟨_, hk⟩ := h.kernelOn
    have hc := he.continuousOn hk h.nonlin (h.visc.continuousOn_free h.hab f)
    have ha : U a = f := by simpa only [prop_self] using he.initial h.hab
    refine ⟨hc, ha, Duhamel.congr ?_ hcoe.symm (fun _ _ => rfl)⟩
    apply (duhamel_buc_iff h.visc (.inr rfl) (h.histOn he.toTraj)).mpr
    rw [ha]
    exact fun _ ht => he.eqn ht
  · rintro ⟨hc, rfl, hd⟩
    have ht := Traj.of_continuousOn hc
    have he := (duhamel_buc_iff h.visc (.inr rfl) (h.histOn ht)).mp
      (hd.congr hcoe (fun _ _ => rfl))
    exact ⟨ht, fun t h => he t h⟩

theorem periodic (he : SolvesBUC a b ν Nb f U)
    (hf : IsPer L ⇑f) (ht : t ∈ Icc a b) : IsPer L ⇑(U t) := by
  intro i x
  let p : V d := L • unitVec i
  let A := BUC.shiftLI (k := n+1) (F := E) ℝ p
  let W (t) := A (U t)
  have he' : SolvesBUC a b ν Nb f W := by
    obtain ⟨hc, ha, hd⟩ := h.solves_iff.mp he
    refine h.solves_iff.mpr ⟨A.continuous.comp_continuousOn hc, ?_, ?_⟩
    · change A (U a) = _
      rw [ha]
      refine BUC.ext (fun y => ?_)
      change f (p+y) = _
      rw [add_comm p]
      exact hf i y
    · intro s hs t ht hst x
      change U t (p+x) = heat _ (fun y => U s (p+y)) x + _
      rw [heat_shift]
      refine (hd s hs t ht hst _).trans ?_
      dsimp
      congr 1
      refine integral_congr_Ioo hst (fun r hr => ?_)
      have hm : r ∈ Icc a b := ⟨hs.1.trans hr.1.le, hr.2.le.trans ht.2⟩
      have heq : N r (W r) = fun y => N r (U r) (p+y) := funext (h.shift _ hm i _)
      rw [heq, heat_shift]
  obtain ⟨_, hk⟩ := h.kernelOn
  rw [add_comm x]
  exact congrArg (fun g : BUC (n+1) (V d) E => g x) (he'.unique hk h.nonlin he ht)

theorem raw (he : SolvesBUC a b ν Nb f U) (hf : IsPer L ⇑f) :
    CxPer (n+1 : ℕ) L (fun t => ⇑(U t)) (Icc a b) ∧
    Duhamel ν (fun t => N t (U t)) (fun t => ⇑(U t)) (Icc a b) ∧
    ⇑(U a) = ⇑f := by
  obtain ⟨hc, ha, hd⟩ := h.solves_iff.mp he
  exact ⟨.of_buc hc (fun _ ht => h.periodic he hf ht), hd, by rw [ha]⟩

theorem lift (hu : CxPer (n+1 : ℕ) L u (Icc a b))
    (hd : Duhamel ν (fun t => N t (u t)) u (Icc a b)) :
    SolvesBUC a b ν Nb (toBUC (n+1) (u a)) (fun t => toBUC (n+1) (u t)) :=
  h.solves_iff.mpr ⟨hu.continuousOn_toBUC h.hL, rfl,
    hd.congr (fun t ht => congrArg _ (hu.coe_toBUC h.hL t ht)) (hu.coe_toBUC h.hL)⟩

theorem unique {v : ℝ → V d → E}
    (hu : CxPer (n+1 : ℕ) L u (Icc a b))
    (hv : CxPer (n+1 : ℕ) L v (Icc a b))
    (hd : Duhamel ν (fun t => N t (u t)) u (Icc a b))
    (he : Duhamel ν (fun t => N t (v t)) v (Icc a b))
    (ha : u a = v a) : EqOn u v (Icc a b) := by
  have hd' := h.lift hu hd
  rw [ha] at hd'
  obtain ⟨_, hk⟩ := h.kernelOn
  have heq := hd'.unique hk h.nonlin (h.lift hv he)
  intro t ht
  exact (hu.coe_toBUC h.hL t ht).symm.trans
    ((congrArg (fun g : BUC (n+1) (V d) E => ⇑g) (heq ht)).trans (hv.coe_toBUC h.hL t ht))

theorem exists_of_prior {g : V d → E} (hg : SpatiallyPeriodic (n+1 : ℕ) L g)
    (hp : ∃ C, ∀ t ∈ Ico a b, ∀ u,
      CxPer (n+1 : ℕ) L u (Icc a t) →
      Duhamel ν (fun s => N s (u s)) u (Icc a t) → u a = g →
      bcNorm (n+1) (u t) ≤ C) :
    ∃ u, CxPer (n+1 : ℕ) L u (Icc a b) ∧
      Duhamel ν (fun t => N t (u t)) u (Icc a b) ∧ u a = g := by
  obtain ⟨_, hk⟩ := h.kernelOn
  obtain ⟨U, hU⟩ := hk.exists_of_prior h.nonlin (.of_continuousOn
    (h.visc.continuousOn_free h.hab (hg.buc h.hL))) (by
      obtain ⟨C, hc⟩ := hp
      refine ⟨C, fun t ht U he => ?_⟩
      obtain ⟨hu, hd, ha⟩ := (h.mono ⟨ht.1, ht.2.le⟩).raw he hg.per
      rw [BUC.norm_eq]
      exact hc t ht (fun r => ⇑(U r)) hu hd ha)
  exact ⟨_, h.raw hU hg.per⟩

theorem exists_of_growth {g : V d → E} (hg : SpatiallyPeriodic (n+1 : ℕ) L g)
    (hp : ∃ C, ∀ t ∈ Icc a b, ∀ x, ‖Nb t x‖ ≤ C * (1 + ‖x‖)) :
    ∃ u, CxPer (n+1 : ℕ) L u (Icc a b) ∧
      Duhamel ν (fun t => N t (u t)) u (Icc a b) ∧ u a = g := by
  obtain ⟨_, hk⟩ := h.kernelOn
  obtain ⟨U, hU⟩ := hk.exists_of_growth h.nonlin (.of_continuousOn
    (h.visc.continuousOn_free h.hab (hg.buc h.hL))) hp
  exact ⟨_, h.raw hU hg.per⟩

end Setup
end

/-! ## Transport polynomial -/

section
open Volterra
variable {𝕜 : Type} [RCLike 𝕜] {ν : ℝ → 𝕜} {a b s t : ℝ}

variable {X V Y : Type} [NormedAddCommGroup X] [NormedAddCommGroup V]
  [NormedAddCommGroup Y] [NormedSpace 𝕜 X] [NormedSpace 𝕜 V] [NormedSpace 𝕜 Y]
variable (B : V →L[𝕜] X →L[𝕜] Y)

def poly (A : ℝ → X →L[𝕜] V) (H : ℝ → V) (F : ℝ → Y) (t : ℝ) (x : X) : Y :=
  -B (H t + A t x) x + F t

variable {A : ℝ → X →L[𝕜] V} {H : ℝ → V} {F : ℝ → Y}

/-- Uniform local Lipschitz estimates and measurability for the polynomial. -/
theorem poly_ball (P M N R : ℝ) :
    ∃ C, ∀ {A H F},
    HistOn A (Icc a b) → HistOn H (Icc a b) → HistOn F (Icc a b) →
    Bound a b P A → Bound a b M H → Bound a b N F →
    NonlinBall a b R C (poly B A H F) := by
  let L := ‖B‖ * (M + P * R) + ‖B‖ * P * R
  refine ⟨max L (max 0 N), ?_⟩
  intro A H F ha hh hf hA hH hF
  refine ⟨le_max_of_le_right (le_max_left ..), fun x => ?_, fun t ht => ?_, ?_⟩
  · unfold poly
    exact (((hh.add (ha.map (.apply 𝕜 V x))).bilin (.const x) B).neg.add hf).meas
  · simpa only [poly, map_zero, neg_zero, zero_add] using
      ((hF ht).trans (le_max_right 0 N)).trans (le_max_right L _)
  · intro t ht x y hx hy
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_left ..) (norm_nonneg _))
    let v := H t + A t x
    have heq : poly B A H F t x - poly B A H F t y =
        -(B v (x-y) + B (A t (x-y)) y) := by
      rw [poly, poly, map_sub, map_sub, show A t x - A t y = v - (H t + A t y)
        from (add_sub_add_left_eq_sub ..).symm, map_sub, sub_apply]
      dsimp only [v]
      abel
    rw [heq, norm_neg]
    have hv := norm_add_le_of_le (hH ht) ((A t).le_of_opNorm_le_of_le (hA ht) hx)
    exact (norm_add_le_of_le (B.le_of_opNorm₂_le_of_le le_rfl hv le_rfl)
      (B.le_of_opNorm₂_le_of_le le_rfl ((A t).le_of_opNorm_le (hA ht) _) hy)).trans_eq
        (by dsimp only [L]; ring)

theorem poly_nonlin (ha : HistOn A (Icc a b)) (hh : HistOn H (Icc a b))
    (hf : HistOn F (Icc a b)) :
    NonlinOn a b (poly B A H F) := by
  intro R _
  obtain ⟨P, hp⟩ := HistOn.volterra ha
  obtain ⟨M, hm⟩ := HistOn.volterra hh
  obtain ⟨N, hn⟩ := HistOn.volterra hf
  obtain ⟨C, hc⟩ := poly_ball (a := a) (b := b) B P M N R
  exact ⟨C, hc ha hh hf hp hm hn⟩

theorem poly_growth (hh : HistOn H (Icc a b)) (hf : HistOn F (Icc a b)) :
    ∃ C, ∀ t ∈ Icc a b, ∀ x, ‖poly B 0 H F t x‖ ≤ C * (1 + ‖x‖) := by
  obtain ⟨M, hm⟩ := HistOn.volterra hh
  obtain ⟨N, hn⟩ := HistOn.volterra hf
  refine ⟨max (‖B‖ * M) N, fun t ht x => ?_⟩
  simp only [poly, Pi.zero_apply, zero_apply, add_zero]
  rw [mul_add, mul_one, add_comm (max ..)]
  refine norm_add_le_of_le ?_ (le_max_of_le_right (hn ht))
  rw [norm_neg]
  exact (B _).le_of_opNorm_le (le_max_of_le_left (B.le_of_opNorm_le_of_le le_rfl (hm ht))) x

end

/-! ## Passive equations -/

section
variable {a b : ℝ}

/-- Uniqueness on prefixes identifies solutions with canonical selectors. -/
theorem eq_select {X : Type*} {P : (ℝ → X) → Set ℝ → Prop}
    {u : ℝ → X} {f : X} (hi : u a = f)
    (hu : ∀ t ∈ Icc a b, Icc a t ⊆ Icc a b →
      P u (Icc a t) ∧ ∀ v, P v (Icc a t) → u a = v a → EqOn u v (Icc a t)) :
    EqOn u (select P a f) (Icc a b) := by
  intro t ht
  obtain ⟨he, uniq⟩ := hu t ht (Icc_subset_Icc_right ht.2)
  have h : ∃ v, P v (Icc a t) ∧ v a = f := ⟨u, he, hi⟩
  unfold select
  rw [dite_eq_left h]
  exact uniq _ h.choose_spec.1 (hi.trans h.choose_spec.2.symm) (right_mem_Icc.mpr ht.1)

variable {d : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {k : ℕ∞ω} {L : ℝ} {n : ℕ} {u : ℝ → V d → E}

theorem cxPer_of_ge (hn : n ≤ k) (hk : k ≤ ∞) {I : Set ℝ}
    (h : ∀ m : ℕ, n ≤ m → m ≤ k → CxPer m L u I) :
    CxPer k L u I := by
  induction k with
  | top => simp at hk
  | coe k =>
    induction k with
    | top =>
      apply cxPer_infty_iff.mpr
      exact fun j => (h _ (le_max_left n j) (WithTop.coe_le_coe.mpr le_top)).of_le
        (by exact_mod_cast le_max_right n j)
    | coe k =>
      exact h k (by simpa using hn) le_rfl

variable {𝕜 : Type} [RCLike 𝕜] [NormedSpace 𝕜 E]
  {ν : ℝ → 𝕜} {B : (V d → V d 𝕜) → (V d → E) → V d → E}
  {v : ℝ → V d → V d 𝕜} {F : ℝ → V d → E} {f : V d → E}

/-- Transport nonlinearity in BUC with linear feedback `A` (passive: `A = 0`). -/
def trPoly (hB : IsTransport B) (m : ℕ)
    (A : ℝ → BUC (m+1) (V d) E →L[𝕜] BUC (m+1) (V d) (V d 𝕜))
    (H : ℝ → V d → V d 𝕜) (F : ℝ → V d → E) : ℝ → BUC (m+1) (V d) E → BUC m (V d) E :=
  poly (hB.bucBil.lift m) A (toBUC (m+1) ∘ H)
    (fun t => BUC.orderCLM 𝕜 (Nat.le_succ m) (toBUC (m+1) (F t)))

theorem Diffusive.tr_setup (h : Diffusive ν (Icc a b)) (hB : IsTransport B)
    (hL : 0 < L) (hab : a ≤ b)
    (hv : MeasPer (n+1) L v (Icc a b)) (hF : CxRPer (n+1 : ℕ) L F (Icc a b)) :
    Setup L a b ν (fun t g => -B (v t) g + F t) (trPoly hB n 0 v F) ∧
    ∃ C, ∀ t ∈ Icc a b, ∀ x, ‖trPoly hB n 0 v F t x‖ ≤ C * (1 + ‖x‖) := by
  have hh := hv.histOn_toBUC hL measurableSet_Icc
  have hf := ((hF.brcOn_toBUC hL).histOn measurableSet_Icc).map
    (BUC.orderCLM 𝕜 (Nat.le_succ n))
  refine ⟨⟨hL, hab, h, poly_nonlin _ (.const _) hh hf, ?_, ?_⟩, poly_growth _ hh hf⟩
  · intro t ht g
    simp only [trPoly, poly, Pi.zero_apply, zero_apply, add_zero]
    exact congrArg₂ (fun x y => -B x g + y) (hv.coe_toBUC hL t ht) (hF.coe_toBUC hL t ht)
  · intro t ht i g x
    have ev : (fun y => v t (L • unitVec i + y)) = v t := by
      funext y
      rw [add_comm, hv.per t ht]
    simp only [Pi.add_apply, Pi.neg_apply]
    rw [← hB.bucBil.shift, ev, add_comm _ x, hF.per t ht]

variable [CompleteSpace E]

namespace Visc

variable (h : Visc ν (Icc a b)) (hB : IsTransport B) (hL : 0 < L) (hab : a ≤ b)
include h hB hL hab

omit hab in
theorem eq_trSelect (hv : CxRPer 2 L v (Icc a b)) (hF : CxRPer 2 L F (Icc a b))
    (hu : CxPer 2 L u (Icc a b)) (he : TransportEquation B ν v F u (Icc a b)) (hi : u a = f) :
    EqOn u (trSelect B L ν v F a f) (Icc a b) := by
  refine eq_select hi fun t ht hs => ⟨⟨hu.mono hs, he.mono hs⟩, fun w hw => ?_⟩
  have hsetup := ((h.mono hs).diffusive.tr_setup (n := 1) hB hL ht.1
    ((hv.mono hs).measPer hL measurableSet_Icc) (hF.mono hs)).1
  have hv₁ := (hv.mono hs).of_le (show (1 : ℕ∞ω) ≤ 2 by decide)
  have hF₀ := (hF.mono hs).of_le (show (0 : ℕ∞ω) ≤ 2 by decide)
  exact hsetup.unique (hu.mono hs) hw.1
    (((h.mono hs).trEq_iff_duhamel hB hL hv₁ hF₀ (hu.mono hs)).mp (he.mono hs))
    (((h.mono hs).trEq_iff_duhamel hB hL hv₁ hF₀ hw.1).mp hw.2)

theorem solve_tr (hk : 2 ≤ k) (hk' : k ≤ ∞)
    (hv : CxRPer k L v (Icc a b)) (hF : CxRPer k L F (Icc a b)) (hf : SpatiallyPeriodic k L f) :
    CxPer k L (trSelect B L ν v F a f) (Icc a b) ∧
    TransportEquation B ν v F (trSelect B L ν v F a f) (Icc a b) := by
  let w := trSelect B L ν v F a f
  have H (m : ℕ) (hm : 2 ≤ m) (hm' : m ≤ k) :
      CxPer m L w (Icc a b) ∧ TransportEquation B ν v F w (Icc a b) := by
    obtain _|n := m
    · omega
    have hv₂ := hv.of_le hk
    have hF₂ := hF.of_le hk
    obtain ⟨hs, hg⟩ := h.diffusive.tr_setup (n := n) hB hL hab
      ((hv.of_le hm').measPer hL measurableSet_Icc) (hF.of_le hm')
    obtain ⟨u, hu, hd, hi⟩ := hs.exists_of_growth (hf.of_le hm') hg
    have hu₂ := hu.of_le (show (2 : ℕ∞ω) ≤ (n+1 : ℕ) by exact_mod_cast hm)
    have he := (h.trEq_iff_duhamel hB hL
      (hv₂.of_le (by decide)) (hF₂.of_le (by decide)) hu₂).mpr hd
    have heq := (h.eq_trSelect hB hL hv₂ hF₂ hu₂ he hi).symm
    exact ⟨hu.congr heq, he.congr (eqOn_refl ..) (eqOn_refl ..) (eqOn_refl ..) heq⟩
  exact ⟨cxPer_of_ge (n := 2) hk hk' (fun m hm hm' => (H m hm hm').1),
    (H 2 le_rfl hk).2⟩

end Visc
end

/-! ## Active equation -/

variable {𝕜 : Type} [RCLike 𝕜] {a b t L : ℝ} {k n : ℕ}
  {ν σ : ℝ → 𝕜} {H F w : ℝ → R3 → V 3 𝕜} {f : R3 → V 3 𝕜}

/-- Coefficients for the active chamber problem. -/
structure Admissible (k : ℕ) (L a b : ℝ) (ν σ : ℝ → 𝕜) (H F : ℝ → R3 → V 3 𝕜) : Prop where
  hk : 2 ≤ k
  hL : 0 < L
  hab : a ≤ b
  visc : Diffusive ν (Icc a b)
  speed : HistOn σ (Icc a b)
  hH : MeasPer k L H (Icc a b)
  hF : MeasPer k L F (Icc a b)

theorem Admissible.low (h : Admissible k L a b ν σ H F) :
    Admissible 2 L a b ν σ H F :=
  ⟨le_rfl, h.hL, h.hab, h.visc, h.speed, h.hH.of_le h.hL h.hk, h.hF.of_le h.hL h.hk⟩

theorem Admissible.mono (h : Admissible k L a b ν σ H F) (ht : t ∈ Icc a b) :
    Admissible k L a t ν σ H F :=
  have hs := Icc_subset_Icc (le_refl a) ht.2
  ⟨h.hk, h.hL, ht.1, h.visc.mono hs, h.speed.mono hs, h.hH.mono hs, h.hF.mono hs⟩

namespace Admissible

variable [KernelTheory]

theorem setup (h : Admissible (n+1) L a b ν σ H F) :
    Setup L a b ν (fun t w => -lieTwo (H t + σ t • biotSavart L w) w + F t)
      (trPoly .lieTwo n (fun t => σ t • BUC.bsCLM h.hL) H F) := by
  refine ⟨h.hL, h.hab, h.visc, poly_nonlin _ ?_
    (h.hH.histOn_toBUC h.hL measurableSet_Icc)
    ((h.hF.histOn_toBUC h.hL measurableSet_Icc).map _), ?_, ?_⟩
  · exact h.speed.bilin (.const _) (.lsmul 𝕜 𝕜)
  · intro t ht g
    change -lieTwo (⇑(toBUC (n+1) (H t)) + σ t • biotSavart L g) g +
      ⇑(toBUC (n+1) (F t)) = _
    rw [h.hH.coe_toBUC h.hL t ht, h.hF.coe_toBUC h.hL t ht]
  · intro t ht i g x
    have ev : (fun y => (H t + σ t • biotSavart L g) (L • unitVec i + y)) =
        H t + σ t • biotSavart L (fun y => g (L • unitVec i + y)) := by
      funext y
      simp only [Pi.add_apply, Pi.smul_apply, chamber_biotSavart_shift]
      rw [add_comm _ y, h.hH.per t ht]
    simp only [Pi.add_apply, Pi.neg_apply]
    rw [← BUCBil.lieTwo.shift, ev, add_comm _ x, h.hF.per t ht]

theorem eq (h : Admissible 2 L a b ν σ H F) (hw : CxPer 2 L w (Icc a b))
    (he : MildVorticityEquation ν (inducedSpeed L σ H w) F w (Icc a b)) (hi : w a = f) :
    EqOn w (chamberSpeed L ν σ H F a f) (Icc a b) := by
  refine eq_select hi fun t ht hs => ⟨⟨hw.mono hs, he.mono hs⟩, fun u hu => ?_⟩
  exact (setup (n := 1) (h.mono ht)).unique (hw.mono hs) hu.1 (he.mono hs) hu.2

/-- From any sufficiently regular solution, the canonical chamber works. -/
theorem success (h : Admissible k L a b ν σ H F) (hw : CxPer k L w (Icc a b))
    (he : MildVorticityEquation ν (inducedSpeed L σ H w) F w (Icc a b)) (hi : w a = f) :
    MildSpeedRegular k L ν σ H F a f b ∧ EqOn w (chamberSpeed L ν σ H F a f) (Icc a b) := by
  have e := h.low.eq (hw.of_le (by exact_mod_cast h.hk)) he hi
  exact ⟨⟨hw.congr e.symm, he.congr ordConnected_Icc (eqOn_refl ..)
    (inducedSpeed_congr L (eqOn_refl ..) (eqOn_refl ..) e.symm) (eqOn_refl ..) e.symm⟩, e⟩

end Admissible
end Vorticity.Chamber

end

end OAI.Analysis.IncompressibleFlow
