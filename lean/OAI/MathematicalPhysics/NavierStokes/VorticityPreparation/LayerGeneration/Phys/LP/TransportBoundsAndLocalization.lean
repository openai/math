module

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LayerGeneration.Phys.LP.Weighted
import OAI.Analysis.Calculus.JetBounds.Special


open OAI.Analysis.Calculus.JetBounds OAI.Analysis.Calculus.JointSpatial
open OAI.Analysis.Calculus.RightDerivative OAI.Analysis.IncompressibleFlow.Vorticity
open OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace VorticityPreparation.LayerGeneration.Phys.LP

open Filter Set
open scoped Topology ContDiff FastVector FastLens

section

variable {K : Type} [RCLike K] {p : TierBudgets} {r : Arena} {s s' : Segment} {a : Air K}
  {O I : Zone} {χ : Field ℝ} {k : Kind} {u : Load K k} {d : Reed} {Θ : ℝ → ℝ} {t : ℝ} {x : R3}

/-! ## Restrictions -/

lemma Small.restrict {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : Field E}
    (h : Small p s f) (hs : s'.I ⊆ s.I) :
    Small p s' f :=
  fun t ht => h t (hs ht)

lemma restrictArena (h : r.Good p s) (hs : s'.I ⊆ s.I) : r.Good p s' :=
  ⟨h.lo, h.hi, h.reg.mono hs, fun _ ht => h.bound _ (hs ht)⟩

lemma restrictMask (h : Mask r s χ) (hs : s'.I ⊆ s.I) : Mask r s' χ :=
  ⟨h.reg.mono hs, h.passive.mono hs, fun _ ht => h.range _ (hs ht)⟩

lemma Air.Good.restrict (h : a.Good p r s) (hs : s'.I ⊆ s.I) :
    a.Good p r s' :=
  ⟨h.regv.mono hs, h.regv'.mono hs, h.regν.mono hs, h.regν'.mono hs,
    fun _ ht => h.divv _ (hs ht), fun _ ht => h.divv' _ (hs ht), h.diff,
    fun _ ht => h.diffν _ (hs ht), fun _ ht => h.diffν' _ (hs ht)⟩

lemma Shelter.restrict (h : Shelter p r s a χ) (hs : s'.I ⊆ s.I) :
    Shelter p r s' a χ :=
  ⟨restrictMask h.mask hs, h.small.restrict hs,
    fun _ ht => h.grad _ (hs ht), fun _ ht => h.quiet _ (hs ht)⟩

lemma Load.Good.restrict (h : u.Good p r s a) (hs : s'.I ⊆ s.I) :
    u.Good p r s' a :=
  ⟨h.regf.mono hs, h.regg.mono hs,
    fun e => (h.smallf e).restrict hs, fun e => (h.smallg e).restrict hs,
    HasDtR.mono h.eqf hs, HasDtR.mono h.eqg hs⟩

lemma Carries.restrict (h : Carries p r s a O I χ u) (hs' : s'.Good) (hs : s'.I ⊆ s.I) :
    Carries p r s' a O I χ u :=
  ⟨⟨hs', restrictArena h.arena hs, h.air.restrict hs⟩,
    ⟨fun _ ht => h.cuts.1 _ (hs ht), fun _ ht => h.cuts.2 _ (hs ht)⟩,
    h.shelter.restrict hs, h.cargo.restrict hs⟩

/-! ## Backward chunk induction -/

/-- Peel off the last chunk (across which Θ grows by the full
chunk factor, unless this is the only chunk). -/
lemma Ground.induct (hg : Ground p r s Θ) {P : ℝ → Prop}
    (step : ∀ t ∈ s.I, ∀ c ∈ Icc s.a t,
      Θ t ≤ p.tierBudget 117000 * Θ c →
      (c = s.a ∨ Θ t = p.tierBudget 117000 * Θ c ∧ P c) → P t) :
    ∀ t ∈ s.I, P t := by
  suffices aux : ∀ n : ℕ, ∀ t ∈ s.I, Θ t ≤ n → P t by
    intro t ht
    exact aux ⌈Θ t⌉₊ t ht (Nat.le_ceil _)
  intro n
  induction n with
  | zero =>
    intro t ht hn
    exfalso
    push_cast at hn
    pay [hn, (hg.range t ht).1]
  | succ n ih =>
    intro t ht hn
    by_cases h : Θ t ≤ p.tierBudget 117000 * Θ s.a
    · exact step t ht s.a ⟨le_rfl, ht.1⟩ h (.inl rfl)
    have hsub : Icc s.a t ⊆ s.I := Icc_subset_Icc_right ht.2
    have hp := (hg.range t ht).1
    obtain ⟨c, hc, he⟩ := intermediate_value_Icc ht.1 (hg.cont.mono hsub)
      (show Θ t / p.tierBudget 117000 ∈ Icc (Θ s.a) (Θ t) from
        ⟨by payfund [hp, not_le.mp h], by payfund [hp]⟩)
    have he' : Θ t = p.tierBudget 117000 * Θ c := by rw [he, mul_div_cancel₀ _ (p.pos _).ne']
    refine step t ht c hc he'.le (.inr ⟨he', ih c (hsub hc) ?_⟩)
    push_cast at hn
    have : Θ c + 1 ≤ Θ t := by payfund [he', (hg.range _ (hsub hc)).1]
    linarith only [this, hn]

lemma Ground.growth (hg : Ground p r s Θ) {A : ℝ} (hA : 0 ≤ A) (ht : t ∈ s.I) :
    A ≤ (Θ t / Θ s.a) ^ 100 * A := by
  have ha : s.a ∈ s.I := ⟨le_rfl, ht.1.trans ht.2⟩
  pay [hA, hg.mono ha ht ht.1, (hg.range _ ha).1]

/-! ## Tame frames -/

lemma KeepsPace.const {ρ} (hr : (∀ t ∈ s.I, ρ t = 0) ∨ k = .scalar) (A : ℝ) :
    KeepsPace s k ρ (fun _ => A) := by
  refine ⟨0, .const .., continuousOn_const, fun t ht i => ?_⟩
  rcases hr with h | rfl
  · cases k <;> simp [h _ ht, Kind.growth]
  · simp [Kind.growth]

lemma Gain.const {ρ} (hr : (∀ t ∈ s.I, ρ t = 0) ∨ k = .scalar)
    {A : ℝ} (hA : (p.bond 156000)⁻¹ ≤ A) :
    Gain p s k ρ (fun _ => A) :=
  ⟨fun _ _ => hA, .const hr A⟩

attribute [local trop_rule] norm_ofRealMat

lemma Reed.TameAt.balance (ht : d.TameAt p t x) (ha : a.Good p r s)
    (hm : MildAt p r a t x) : BalanceAt p r a d t x := by
  obtain ⟨hu, hj, hj'⟩ := hm
  obtain ⟨hd, hb, hc, hg⟩ := ht
  obtain ⟨hσ, hdiff⟩ := ha.diff
  constructor
  · exact hd
  · intro i; payfund [hu, hc, hg i, hσ, hdiff]
  · payfund [hj, hb, hc]
  · payfund [hj', hb, hc]

lemma Reed.TameAt.compare (ht : d.TameAt p t x) (v : k.E K) :
    ‖k.basis K d t x v‖ ≤ p.tierBudget 117000 * ‖v‖ ∧
    ‖v‖ ≤ p.tierBudget 117000 * ‖k.basis K d t x v‖ := by
  have step {B C : Mat 3 3} (hb : ‖B‖ ≤ p.tierBudget 117000) (hc : ‖C‖ ≤ p.tierBudget 117000) (z) :
      ‖k.frame K B C z‖ ≤ p.tierBudget 117000 * ‖z‖ :=
    (ContinuousLinearMap.le_opNorm ..).trans (mul_le_mul_of_nonneg_right
      (k.norm_frame K _ _ (by payfund []) hb hc) (norm_nonneg _))
  have he : k.frame K (d.C t x) (d.B t x) (k.basis K d t x v) = v :=
    DFunLike.congr_fun (k.frame_inv K ht.dual) v
  exact ⟨step ht.B ht.C v, (congrArg norm he).symm.trans_le (step ht.C ht.B _)⟩

open Weighted

variable {A : ℝ → ℝ}

lemma viable {σ x} (h : (p.bond 156000)⁻¹ ≤ x) : Viable p σ x :=
  ⟨by payfund [h], fun _ => h⟩

lemma focus_tame (h : Office p r s a)
    (hd : d.Good p r s)
    (hw : ∀ t ∈ s.I, ∀ x, O t x → d.TameAt p t x)
    (hm : ∀ t ∈ s.I, ∀ x, O t x → MildAt p r a t x)
    (hA : ∀ t ∈ s.I, Viable p a.σ (A t))
    (pace : KeepsPace s k d.ρ A) :
    Focus p r s a O (k := k) (fun _ _ y => ‖y‖) (p.tierBudget 117000) A := by
  refine focus_basis h hd ?_ hA pace (by payfund []) ?_
  · exact fun t ht x hx => (hw t ht x hx).balance h.air (hm _ ht _ hx)
  · exact fun t ht x hx y => (hw t ht x hx).compare y

/-- Amplitude accepted by the coarse estimate; in the dry case even zero works. -/
abbrev AboveFloor (p : TierBudgets) (σ A : ℝ) := (p.bond 156000)⁻¹ ≤ A ∨ σ = 0 ∧ 0 ≤ A

lemma AboveFloor.nonneg {σ x} (h : AboveFloor p σ x) : 0 ≤ x :=
  h.elim (fun l => (inv_nonneg.mpr (p.pos _).le).trans l) And.right

lemma AboveFloor.up {σ x y} (h : AboveFloor p σ x) (le : x ≤ y) : AboveFloor p σ y :=
  h.imp (·.trans le) (fun e => ⟨e.1, e.2.trans le⟩)

lemma AboveFloor.viable_of_lt {σ x y} (h : AboveFloor p σ x) (lt : x < y) :
    Viable p σ y :=
  ⟨h.nonneg.trans_lt lt, fun nz => (h.resolve_right (nz <| ·.1)).trans lt.le⟩

lemma raise_price {x y a b : ℝ} (h : x ≤ a ∧ y ≤ a) (le : a ≤ b) : x ≤ b ∧ y ≤ b :=
  ⟨h.1.trans le, h.2.trans le⟩

/-! ## Main transport estimates -/

namespace Cover

variable (h : Cover p r s a O I) (ho : Office p r s a)
  (hu : u.Good p r s a)
include h ho hu

lemma start : ∃ χ, Carries p r s a O I χ u :=
  have ⟨χ, hχ, cut⟩ := h
  ⟨χ, ho, cut, hχ, hu⟩

/-- The unweighted sharp price from `Weighted.law`. -/
lemma sharp {P C} (hp : Focus p r s a O P C A)
    (hi : Priced O P u.f u.g s.a (A s.a))
    (hf : ∀ t ∈ s.I, Priced O P u.F u.G t (A t))
    (ht : t ∈ s.I) {b} (hb : 1e30 * C ^ 2 * A t ≤ b) :
    Priced I P u.f u.g t b :=
  have ⟨_, hh⟩ := h.start ho hu
  finish hh ht (law hh hp (holds (hp.viable _ ⟨le_rfl, ho.segment.le⟩).pos.le hi) hf ht) hb

/-- Given a tame frame and mild wind errors, physical bounds track
the frame rate (with fixed overhead). -/
lemma sheltered {d : Reed} (hd : d.Good p r s)
    (ht : ∀ t ∈ s.I, ∀ x, O t x → d.TameAt p t x)
    (hm : ∀ t ∈ s.I, ∀ x, O t x → MildAt p r a t x)
    {A} (hA : Gain p s k d.ρ A)
    (h₀ : ∀ x, O s.a x → u.bound s.a x (A s.a))
    (hf : ∀ t ∈ s.I, ∀ x, O t x → u.force t x (A t)) :
    ∀ t ∈ s.I, ∀ x, I t x → u.bound t x (p.tierBudget 117100 * A t) :=
  fun _ htime => h.sharp ho hu (focus_tame ho hd ht hm (fun _ ht => viable (hA.1 _ ht)) hA.2)
    h₀ hf htime (by payfund [hA.1 _ htime])

/-- For a potentially costly frame we need to pay the data and
measure the results **in that frame**. Requires local balance conditions. -/
lemma framed {d : Reed} (hd : d.Good p r s)
    (hb : ∀ t ∈ s.I, ∀ x, O t x → BalanceAt p r a d t x)
    {A} (hA : Gain p s k d.ρ A)
    (h₀ : ∀ x, O s.a x → u.boundIn d s.a x (A s.a))
    (hf : ∀ t ∈ s.I, ∀ x, O t x → u.forceIn d t x (A t)) :
    ∀ t ∈ s.I, ∀ x, I t x → u.boundIn d t x (p.tierBudget 0 * A t) := by
  have foc : Focus p r s a O (fun t x => k.size d t x) 1 A :=
    focus_basis ho hd hb (fun _ ht => viable (hA.1 _ ht)) hA.2 le_rfl
      (fun t _ x _ y => by rw [k.norm_basis K]; simp)
  exact fun _ ht => h.sharp ho hu foc h₀ hf ht (by payfund [hA.1 _ ht])

/-- Crude version. Even with no frame information:
tiny input ⇒ tiny output, with some exponential loss allowed. -/
lemma overheated (hm : ∀ t ∈ s.I, ∀ x, O t x → MildAt p r a t x)
    (h₀ : ∀ x, O s.a x → u.bound s.a x (p.bond 156000)⁻¹)
    (hf : ∀ t ∈ s.I, ∀ x, O t x → u.force t x (p.bond 156000)⁻¹) :
    ∀ t ∈ s.I, ∀ x, I t x → u.bound t x (p.bond 155990)⁻¹ := by
  let A t := (p.bond 156000)⁻¹ * Real.exp (p.tierBudget 111100 * t)
  have hlo t (ht : t ∈ s.I) : (p.bond 156000)⁻¹ ≤ A t := by
    unfold A
    payfund [Real.one_le_exp (show 0 ≤ p.tierBudget 111100 * t by payfund [ht.1, ho.segment.lo])]
  have hr : Focus p r s a O (k := k) (fun _ _ y => ‖y‖) 1 A := by
    refine ⟨fun _ ht => viable (hlo _ ht), le_rfl, fun _ _ => 1,
      fun _ _ _ _ _ => by simp, .const _, fun _ _ _ => ?_,
      fun t => p.tierBudget 111100 * A t, ?_, ?_, ?_⟩
    · exact ⟨ContinuousLinearMap.norm_id_le.trans (by payfund []),
        fun i => by rw [partialDeriv_const, norm_zero]; payfund []⟩
    · refine ⟨by unfold A; fun_prop, fun t _ => HasDerivAt.hasDerivWithinAt ?_⟩
      refine ((((hasDerivAt_id' t).const_mul _).exp).const_mul _).congr_deriv ?_
      unfold A; ring
    · unfold A; fun_prop
    · intro t ht x hx
      have ht' := Ico_subset_Icc_self ht
      rw [mul_div_cancel_right₀ _ (show A t ≠ 0 from ne_of_gt (by payfund [hlo t ht']))]
      exact sharp_one ho.arena ho.air ht' (hm _ ht' _ hx.self_of_nhds)
  intro t ht x hx
  have ha : s.a ∈ s.I := ⟨le_rfl, ho.segment.le⟩
  refine h.sharp ho hu hr
    (fun x hx => raise_price (h₀ x hx) (hlo _ ha))
    (fun t ht x hx => raise_price (hf t ht x hx) (hlo _ ht)) ht ?_ x hx
  have : Real.exp (p.tierBudget 111100 * t) ≤ p.bond 111100 := by
    rw [p.bond_eq, Real.exp_le_exp]
    payfund [ht.2, ho.segment.hi]
  unfold A
  payfund [this]

/-- Coarse estimate with controlled clock losses.
We grow like Θ^100 and even allow forcing to grow at this rate. -/
lemma coarse_growing {Θ} (hΘ : Ground p r s Θ)
    (hm : ∀ t ∈ s.I, ∀ x, O t x → MildAt p r a t x)
    {A : ℝ} (hA : AboveFloor p a.σ A)
    (h₀ : ∀ x, O s.a x → u.bound s.a x A)
    (hf : ∀ t ∈ s.I, ∀ x, O t x → u.force t x ((Θ t / Θ s.a) ^ 100 * A)) :
    ∀ t ∈ s.I, ∀ x, I t x →
      u.bound t x (p.tierBudget 117100 * (Θ t / Θ s.a) ^ 100 * A) := by
  obtain ⟨χ, hc⟩ := h.start ho hu
  have hp := hA.nonneg
  let P : Gauge K k := fun _ _ y => ‖y‖
  -- Target heat-weighted amplitude. On a chunk ending at t we'll propagate
  -- at the constant amplitude endPrice t, paying chunk losses out of D.
  let endPrice t := (Θ t / Θ s.a) ^ 100 * A
  let D := 1e30 * (p.tierBudget 117000) ^ 2
  have hbase := (hΘ.range _ ⟨le_rfl, ho.segment.le⟩).1
  suffices ∀ t ∈ s.I, Holds p O χ P u.f u.g t (D * endPrice t) by
    intro t ht
    exact finish hc ht (this t ht)
      (by unfold D endPrice; payfund [hp, hbase, (hΘ.range t ht).1])
  refine hΘ.induct ?_
  intro t ht c ha chunk ih
  let s' : Segment := ⟨c, t⟩
  have sub : s'.I ⊆ s.I := Icc_subset_Icc ha.1 ht.2
  have hh := hc.restrict ⟨ho.segment.lo.trans ha.1, ha.2, ht.2.trans ho.segment.hi⟩ sub
  obtain ⟨d, hρ, hd, hw⟩ := hΘ.chunk c t ha.1 ha.2 ht.2 chunk
  have higher : A ≤ endPrice t := hΘ.growth hp ht
  have init : Holds p O χ P u.f u.g c (endPrice t) := by
    rcases ih with rfl | ⟨he, ih⟩
    · exact holds_mono higher (holds hp h₀)
    · exact holds_mono (by unfold D endPrice; payfund [hp, he, hbase, (hΘ.range t ht).1]) ih
  -- Allow zero price in the dry case by a limit.
  suffices ∀ B > endPrice t, Holds p O χ P u.f u.g t (D * B) by
    intro x hx
    have lim : Tendsto (D * ·) (𝓝[>] (endPrice t)) (𝓝 (D * endPrice t)) :=
      tendsto_const_nhds.mul nhdsWithin_le_nhds
    exact ⟨ge_of_tendsto lim (eventually_mem_nhdsWithin.mono fun _ h => (this _ h _ hx).1),
      ge_of_tendsto lim (eventually_mem_nhdsWithin.mono fun _ h => (this _ h _ hx).2)⟩
  intro B hB
  have hb := higher.trans_lt hB
  have foc := focus_tame (O := O) (k := k) hh.toOffice hd (fun _ ht x _ => hw _ ht x)
    (fun _ ht => hm _ (sub ht))
    (fun _ _ => hA.viable_of_lt hb)
    (KeepsPace.const (.inl fun _ _ => by rw [hρ]; rfl) B)
  refine law hh foc (holds_mono hB.le init) ?_ ⟨ha.2, le_rfl⟩
  intro u hu x hx
  have less : endPrice u ≤ endPrice t := by
    unfold endPrice
    pay [hp, hbase, hΘ.mono (sub hu) ht hu.2, (hΘ.range u (sub hu)).1]
  exact raise_price (hf _ (sub hu) _ hx) (less.trans hB.le)

/-- Same, with uniform forcing bound. -/
lemma coarse {Θ} (hΘ : Ground p r s Θ)
    (hm : ∀ t ∈ s.I, ∀ x, O t x → MildAt p r a t x)
    {A : ℝ} (hA : AboveFloor p a.σ A)
    (h₀ : ∀ x, O s.a x → u.bound s.a x A)
    (hf : ∀ t ∈ s.I, ∀ x, O t x → u.force t x A) :
    ∀ t ∈ s.I, ∀ x, I t x →
      u.bound t x (p.tierBudget 117100 * (Θ t / Θ s.a) ^ 100 * A) :=
  h.coarse_growing ho hu hΘ hm hA h₀
    fun t ht x hx => raise_price (hf t ht x hx) (hΘ.growth hA.nonneg ht)

end Cover
end

variable {p : TierBudgets} {r : Arena} {s : Segment} {K : Type} [RCLike K] {a : Air K} {k : Kind}

/-! ## If there's no coupling velocity -/

/-- Drift with no coupling parameters, at viscosity length 1/V. -/
abbrev Air.one (p : TierBudgets) (ν : ℝ → K) (v : Field (V 3 K)) : Air K :=
  ⟨v, 0, ν, 0, p.V⁻¹⟩

lemma Air.Good.one {ν : ℝ → K} {v : Field (V 3 K)} (reg : CxRPer 1 r.L v s.I)
    (div : ∀ t ∈ s.I, coordDivergence (v t) = 0) (cont : ContinuousOnR ν s.I)
    (diff : ∀ t ∈ s.I, ‖ν t - ((p.V⁻¹ ^ 2 : ℝ) : K)‖ ≤ p.V⁻¹ ^ 2 / p.tierBudget 159000) :
    (Air.one p ν v).Good p r s :=
  ⟨reg, .zero, cont, continuousOnR_of_continuousOn continuousOn_const,
    div, fun _ _ => coordDivergence_op.zero,
    ⟨(by change 0 ≤ p.V⁻¹; payfund []), le_rfl⟩, diff, fun _ _ =>
      norm_zero.le.trans (div_nonneg (sq_nonneg _) (by payfund []))⟩

lemma MildAt.of_small {t x} (hz : a.v' = 0)
    (hv : ‖a.err r t x‖ ≤ (p.tierBudget 117101)⁻¹)
    (hj : ‖fderiv ℝ (a.err r t) x‖ ≤ (p.tierBudget 117101)⁻¹) :
    MildAt p r a t x :=
  ⟨by payfund [hv], (norm_jacobian_le ..).trans (by payfund [hj]), by
    rw [hz, Pi.zero_apply, jacobian_op.zero, Pi.zero_apply, norm_zero]
    payfund []⟩

/-! ## Loads -/

lemma Small.zero {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] :
    Small p s (0 : Field E) :=
  fun _ _ => JetBoundOn.sup_le (fun _ _ => JetBoundAt.zero.weaken (by payfund [])) univ_nonempty

lemma Kind.lie_zero (v : R3 → V 3 K) : k.lie v 0 = 0 := by
  cases k
  · exact lieOne_op.zero_right _
  · exact lieTwo_op.zero_right _
  · exact advect_zero_right (E := K) _

lemma Kind.solves_zero : TransportEquation k.lie a.ν a.v 0 0 s.I := by
  simp only [TransportEquation, Pi.zero_apply, coordLaplacian_zero,
    smul_zero, Kind.lie_zero, sub_zero, add_zero]
  exact HasDtR.const 0 _

namespace Load

variable {g G : Field (k.E K)}

/-- Special case: only a second row. -/
lemma Good.one (hg : CxPer 2 r.L g s.I)
    (sg : a.σ ≠ 0 → Small p s g)
    (eqg : TransportEquation k.lie a.ν a.v G g s.I) :
    (Load.one g G).Good p r s a :=
  ⟨.zero, hg, fun _ => Small.zero, sg, Kind.solves_zero, by
    simpa only [Load.one, Pi.zero_apply, coordLaplacian_zero,
      smul_zero, Kind.lie_zero, sub_zero, add_zero]⟩

/-- Pair of impulses with unforced first row. -/
def impulses (m g G : Field (V 3 K)) : Load K .impulse := ⟨m, g, 0, G⟩

lemma Good.impulses {m g G : Field (V 3 K)} (ha : a.v' = 0)
    (hm : CxPer 2 r.L m s.I) (hg : CxPer 2 r.L g s.I)
    (sm : a.σ ≠ 0 → Small p s m) (sg : a.σ ≠ 0 → Small p s g)
    (eqm : Impulses a.ν a.v 0 m s.I)
    (eqg : Impulses a.ν a.v (fun t x => G t x + a.ν' t • coordLaplacian (m t) x) g s.I) :
    (impulses m g G).Good p r s a := by
  refine ⟨hm, hg, sm, sg, eqm, ?_⟩
  change Impulses a.ν a.v (fun t x => G t x + a.ν' t • coordLaplacian (m t) x -
    lieOne (a.v' t) (m t) x) g s.I
  simpa only [ha, Pi.zero_apply, lieOne_op.zero_left, sub_zero]

variable {d : Reed} {t : ℝ} {x : R3} {A : ℝ}

lemma cheap (y : k.E K) : k.size d t x (0 : k.E K) ≤ k.size d t x y := by
  rw [← k.norm_basis K, ← k.norm_basis K, map_zero, norm_zero]
  exact norm_nonneg _

lemma one_bound (h : ‖g t x‖ ≤ A) : (Load.one g G).bound t x A :=
  ⟨norm_zero.le.trans ((norm_nonneg _).trans h), h⟩

lemma one_force (h : ‖G t x‖ ≤ A) : (Load.one g G).force t x A :=
  ⟨norm_zero.le.trans ((norm_nonneg _).trans h), h⟩

lemma one_boundIn (h : k.size d t x (g t x) ≤ A) : (Load.one g G).boundIn d t x A :=
  ⟨(cheap _).trans h, h⟩

lemma one_forceIn (h : k.size d t x (G t x) ≤ A) : (Load.one g G).forceIn d t x A :=
  ⟨(cheap _).trans h, h⟩

end Load

/-! ## Localization -/

/-- Multiplier of mask gradient: diffusive/drift cost, with a floor for crudes. -/
def price (p : TierBudgets) (r : Arena) (a : Air K) (t : ℝ) (x : R3) : ℝ :=
  max ((p.tierBudget 290000)⁻¹) (p.tierBudget 159010 * (a.σ + ‖a.err r t x‖))

structure Rated (p : TierBudgets) (r : Arena) (s : Segment) (a : Air K) (χ : Field ℝ) (fee : ℝ) :
    Prop where
  mask : Mask r s χ
  grad : ∀ t ∈ s.I, ∀ x, ‖fderiv ℝ (χ t) x‖ * price p r a t x ≤ fee

/-- A mask with small enough gradient to allow cutting. -/
abbrev Shade (p : TierBudgets) (r : Arena) (s : Segment) (a : Air K) (χ : Field ℝ) : Prop :=
  Rated p r s a χ 1

/-- There exists an affordable localization between outer and inner.
Fees in units of the cost (1) for one cut in a `Shade`.
Add fees for intersection. To get a `Cover`, you also need
`QuietAt` (imaginary/tangent speed small). -/
def Hood (p : TierBudgets) (r : Arena) (s : Segment)
    (a : Air K) (outer inner : Zone) (fee : ℝ) : Prop :=
  ∃ χ, Rated p r s a χ (fee * 1e30) ∧ Cuts s χ outer inner

variable {χ ψ : Field ℝ} {c d : ℝ} {O I O' I' : Zone}

lemma Cuts.within (h : Cuts s χ O I) : WithinZone s O I :=
  fun t ht x hx => h.1 t ht x ((h.2 t ht x hx).symm ▸ zero_lt_one)

lemma Cover.within (h : Cover p r s a O I) : WithinZone s O I :=
  h.choose_spec.2.within

private lemma px_nonneg {t : ℝ} {x : R3} : 0 ≤ price p r a t x :=
  le_max_of_le_left (by payfund [])

/-- Pay for a gradient of norm f. -/
lemma affordable (f : ℝ) (hf : 0 ≤ f) (t : ℝ) (x : R3)
    (hd : f ≤ p.tierBudget 290000) (hc : f * (a.σ + ‖a.err r t x‖) ≤ (p.tierBudget 159010)⁻¹) :
    f * price p r a t x ≤ 1 := by
  rw [price, mul_max_of_nonneg _ _ hf, mul_left_comm f (p.tierBudget 159010)]
  exact max_le (by payfund [hd])
    ((mul_le_mul_of_nonneg_left hc (p.pos _).le).trans (by payfund []))

lemma Rated.mono (h : Rated p r s a χ c) (hc : c ≤ d) : Rated p r s a χ d :=
  ⟨h.mask, fun t ht x => (h.grad t ht x).trans hc⟩

lemma Rated.shelter (h : Rated p r s a χ c) (hc : c ≤ 1e70)
    (hq : ∀ t ∈ s.I, ∀ x, 0 < χ t x → QuietAt p a t x) :
    Shelter p r s a χ := by
  refine ⟨h.mask, ?_, ?_, hq⟩
  · intro t ht
    refine JetBoundOn.sup_le (fun x _ =>
      ⟨((h.mask.reg.contDiff ht).of_le (nat_le_infty _)).contDiffAt, ?_⟩) univ_nonempty
    have hm : (p.tierBudget 290000)⁻¹ ≤ price p r a t x := le_max_left ..
    rw [jetNorm_one, Real.norm_of_nonneg (h.mask.range t ht x).1]
    payfund [(h.mask.range t ht x).2, hm, (h.grad t ht x).trans hc]
  · intro t ht x
    rw [← mul_le_mul_iff_right₀ (p.pos 159010), mul_left_comm]
    exact (mul_le_mul_of_nonneg_left (le_max_right ..) (norm_nonneg _)).trans
      ((h.grad t ht x).trans (hc.trans (by payfund [])))

lemma Hood.cover (h : Hood p r s a O I c) (hc : c ≤ 10)
    (hq : ∀ t ∈ s.I, ∀ x, O t x → QuietAt p a t x) : Cover p r s a O I := by
  obtain ⟨χ, hr, hc'⟩ := h
  exact ⟨χ, hr.shelter (by pay [hc])
    (fun t ht x hx => hq t ht x (hc'.1 t ht x hx)), hc'⟩

lemma mask_post (h : Mask r s χ) {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g)
    (hr : MapsTo g (Icc 0 1) (Icc 0 1)) :
    Mask r s (fun t => g ∘ χ t) := by
  refine ⟨⟨h.reg.toSpatialContDiffOn.postcomp g hg, fun t ht => (h.reg.per t ht).comp g⟩, ?_,
    fun t ht x => hr (h.range t ht x)⟩
  intro x
  have h0 := h.passive x
  refine ⟨hg.continuous.comp_continuousOn h0.cont, fun t ht => ?_⟩
  have dg := hg.differentiable (by simp) (χ t x)
  refine (dg.hasFDerivAt.comp_hasDerivWithinAt t (h0.deriv t ht)).congr_deriv ?_
  dsimp only
  simp only [zero_sub, advect_eq_fderiv]
  rw [fderiv_comp _ dg (h.reg.diff (by simp) ⟨ht, trivial⟩),
    ContinuousLinearMap.comp_apply, map_neg]

lemma mask_mul (h : Mask r s χ) (h' : Mask r s ψ) : Mask r s (χ * ψ) := by
  refine ⟨⟨h.reg.toSpatialContDiffOn.mul h'.reg.toSpatialContDiffOn, fun t ht =>
    (h.reg.per t ht).mul (h'.reg.per t ht)⟩, ?_, fun t ht x =>
    ⟨mul_nonneg (h.range t ht x).1 (h'.range t ht x).1,
      (mul_le_of_le_one_left (h'.range t ht x).1 (h.range t ht x).2).trans
        (h'.range t ht x).2⟩⟩
  intro x
  have hx := h.passive x
  have hx' := h'.passive x
  refine ⟨hx.cont.mul hx'.cont, fun t ht =>
    ((hx.deriv t ht).mul (hx'.deriv t ht)).congr_deriv ?_⟩
  dsimp only
  simp only [zero_sub, advect_eq_fderiv]
  rw [Pi.mul_apply, fderiv_mul (h.reg.diff (by simp) ⟨ht, trivial⟩)
    (h'.reg.diff (by simp) ⟨ht, trivial⟩)]
  simp only [add_apply, smul_apply, smul_eq_mul]
  ring

lemma Rated.mul (h : Rated p r s a χ c) (h' : Rated p r s a ψ d) :
    Rated p r s a (χ * ψ) (c + d) := by
  refine ⟨mask_mul h.mask h'.mask, fun t ht x => ?_⟩
  rw [Pi.mul_apply, fderiv_mul (h.mask.reg.diff (by simp) ⟨ht, trivial⟩)
    (h'.mask.reg.diff (by simp) ⟨ht, trivial⟩)]
  refine (mul_le_mul_of_nonneg_right (norm_add_le ..) px_nonneg).trans ?_
  rw [norm_smul, norm_smul, add_mul,
    Real.norm_of_nonneg (h.mask.range t ht x).1, Real.norm_of_nonneg (h'.mask.range t ht x).1,
    add_comm c, mul_assoc, mul_assoc]
  exact add_le_add
    ((mul_le_of_le_one_left (mul_nonneg (norm_nonneg _) px_nonneg) (h.mask.range t ht x).2).trans
      (h'.grad _ ht x))
    ((mul_le_of_le_one_left (mul_nonneg (norm_nonneg _) px_nonneg) (h'.mask.range t ht x).2).trans
      (h.grad _ ht x))

lemma Hood.inter (h : Hood p r s a O I c) (h' : Hood p r s a O' I' d) :
    Hood p r s a (fun t x => O t x ∧ O' t x) (fun t x => I t x ∧ I' t x) (c + d) := by
  obtain ⟨χ, hr, hc⟩ := h
  obtain ⟨ψ, hr', hc'⟩ := h'
  refine ⟨χ * ψ, by rw [add_mul]; exact hr.mul hr', ?_, ?_⟩
  · intro t ht x hx
    have hχ := hr.mask.range t ht x
    have hψ := hr'.mask.range t ht x
    exact ⟨hc.1 t ht x (pos_of_mul_pos_left hx hψ.1), hc'.1 t ht x (pos_of_mul_pos_right hx hχ.1)⟩
  · rintro t ht x ⟨hx, hx'⟩
    rw [Pi.mul_apply, Pi.mul_apply, hc.2 t ht x hx, hc'.2 t ht x hx', mul_one]

lemma Hood.compl (h : Hood p r s a O I c) :
    Hood p r s a (fun t x => ¬I t x) (fun t x => ¬O t x) c := by
  obtain ⟨χ, hr, hc⟩ := h
  refine ⟨_, ⟨mask_post hr.mask (g := fun x => 1 - x) (by fun_prop) ?_, ?_⟩, ?_, ?_⟩
  · exact fun _ hx => ⟨sub_nonneg.mpr hx.2, sub_le_self _ hx.1⟩
  · intro t ht x
    rw [Function.comp_def, fderiv_const_sub, norm_neg]
    exact hr.grad _ ht x
  · exact fun t ht x hp hx => (sub_pos.mp hp).ne (hc.2 _ ht _ hx)
  · intro t ht x hx
    have eq := le_antisymm (not_lt.mp (mt (hc.1 t ht x) hx)) (hr.mask.range t ht x).1
    simp [eq]

/-- Make a warmer zone by cutting a mask. Gradient hypothesis needed only
in the indicated range of levels. -/
lemma cut_warm (h : Mask r s χ) (l u : ℝ) (gap : l + 1e-8 ≤ u) (hc : 0 ≤ c)
    (hp : ∀ t ∈ s.I, ∀ x, χ t x ∈ Icc l u → ‖fderiv ℝ (χ t) x‖ * price p r a t x ≤ c) :
    Hood p r s a (fun t x => l < χ t x) (fun t x => u ≤ χ t x) c := by
  let g := fun v : ℝ => Real.smoothTransition (1e8 * (v - l))
  have lo v (hv : v ≤ l) : g v = 0 :=
    Real.smoothTransition.zero_of_nonpos (by linarith only [hv])
  have hi v (hv : u ≤ v) : g v = 1 :=
    Real.smoothTransition.one_of_one_le (by linarith only [gap, hv])
  refine ⟨_, ⟨mask_post h (g := g) (by unfold g; fun_prop)
    (fun _ _ => ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩), ?_⟩,
    fun t _ x hx => lt_of_not_ge fun hm => hx.ne (lo _ hm).symm, fun t _ x hx => hi _ hx⟩
  intro t ht x
  have D := h.reg.diff (by simp) (show (t, x) ∈ s.I ×ˢ univ from ⟨ht, trivial⟩)
  by_cases hx : χ t x ∉ Icc l u
  · have : fderiv ℝ (g ∘ χ t) x = 0 := by
      rcases not_and_or.mp hx with e | e
      · exact IsLocalMin.fderiv_eq_zero (Eventually.of_forall fun _ =>
          (lo _ (le_of_not_ge e)).trans_le (Real.smoothTransition.nonneg _))
      · exact IsLocalMax.fderiv_eq_zero (Eventually.of_forall fun _ =>
          (Real.smoothTransition.le_one _).trans_eq (hi _ (le_of_not_ge e)).symm)
    rw [this, norm_zero, zero_mul]
    positivity
  let f := fun y => 1e8 * (χ t y - l)
  have j := jetAt_smoothTransition (k := 1) (f x)
  change ‖fderiv ℝ (Real.smoothTransition ∘ f) x‖ * _ ≤ _
  rw [fderiv_comp _ (j.smooth.differentiableAt (by simp)) ((D.sub_const _).const_mul _)]
  refine (mul_le_mul_of_nonneg_right (ContinuousLinearMap.opNorm_comp_le ..) px_nonneg).trans ?_
  unfold f
  rw [fderiv_const_mul (D.sub_const _), fderiv_sub_const, norm_smul]
  pay [hp t ht x (not_not.mp hx), j.fderiv_le (by norm_num) le_rfl,
    show 0 ≤ price p r a t x from px_nonneg]

lemma cut_cold (h : Mask r s χ) (l u : ℝ) (gap : l + 1e-8 ≤ u) (hc : 0 ≤ c)
    (hp : ∀ t ∈ s.I, ∀ x, χ t x ∈ Icc l u → ‖fderiv ℝ (χ t) x‖ * price p r a t x ≤ c) :
    Hood p r s a (fun t x => χ t x < u) (fun t x => χ t x ≤ l) c := by
  simpa only [not_le, not_lt] using (cut_warm h l u gap hc hp).compl

lemma Shade.warm (h : Shade p r s a χ) (l u : ℝ) (gap : l + 1e-8 ≤ u) :
    Hood p r s a (fun t x => l < χ t x) (fun t x => u ≤ χ t x) 1 :=
  cut_warm h.mask l u gap zero_le_one (fun _ ht x _ => h.grad _ ht x)

lemma Shade.cold (h : Shade p r s a χ) (l u : ℝ) (gap : l + 1e-8 ≤ u) :
    Hood p r s a (fun t x => χ t x < u) (fun t x => χ t x ≤ l) 1 :=
  cut_cold h.mask l u gap zero_le_one (fun _ ht x _ => h.grad _ ht x)

/-- Narrow twice inside one affordable transition. -/
lemma Hood.triple (h : Hood p r s a O I c) (hc : c ≤ 10)
    (hq : ∀ t ∈ s.I, ∀ x, O t x → QuietAt p a t x) :
    ∃ I₁ I₂, Cover p r s a O I₁ ∧ Cover p r s a I₁ I₂ ∧ Cover p r s a I₂ I := by
  obtain ⟨χ, hr, hc'⟩ := h
  have make (l u : ℝ) (hl : 0 ≤ l) (hu : l + 1e-8 ≤ u) (A B : Zone)
      (ha : ∀ t ∈ s.I, ∀ x, l < χ t x → A t x) (hb : ∀ t ∈ s.I, ∀ x, B t x → u ≤ χ t x) :
      Cover p r s a A B := by
    obtain ⟨ψ, rp, d⟩ := cut_warm hr.mask l u hu (by norm_num : (0 : ℝ) ≤ 1e32)
      (fun t ht x _ => (hr.grad t ht x).trans (by linarith only [hc]))
    refine ⟨ψ, rp.shelter (by norm_num) (fun t ht x hx => hq t ht x
      (hc'.1 t ht x (hl.trans_lt (d.1 t ht x hx)))), ?_, ?_⟩
    · exact fun t ht x hx => ha t ht x (d.1 t ht x hx)
    · exact fun t ht x hx => d.2 t ht x (hb t ht x hx)
  exact ⟨fun t x => 0.3 ≤ χ t x, fun t x => 0.6 ≤ χ t x,
    make 0 0.3 le_rfl (by norm_num) _ _ hc'.1 (fun _ _ _ => id),
    make 0.3 0.6 (by norm_num) (by norm_num) _ _ (fun _ _ _ => le_of_lt) (fun _ _ _ => id),
    make 0.6 1 (by norm_num) (by norm_num) _ _ (fun _ _ _ => le_of_lt)
      (fun t ht x hx => (hc'.2 t ht x hx).ge)⟩

lemma mask_unit : Mask r s (fun _ _ => 1) := by
  refine ⟨?_, ?_, fun _ _ _ => ⟨zero_le_one, le_rfl⟩⟩
  · exact ⟨cxOn_const _, fun _ _ _ _ => rfl⟩
  · simp
    exact HasDtR.const _ _

lemma shade_unit : Shade p r s a (fun _ _ => 1) :=
  ⟨mask_unit, by intros; simp⟩

lemma shelter_unit (hq : ∀ t ∈ s.I, ∀ x, QuietAt p a t x) :
    Shelter p r s a (fun _ _ => 1) :=
  shade_unit.shelter (by norm_num) (fun t ht x _ => hq t ht x)

lemma cover_unit (hq : ∀ t ∈ s.I, ∀ x, QuietAt p a t x) :
    Cover p r s a (fun _ _ => True) (fun _ _ => True) :=
  ⟨_, shelter_unit hq, fun _ _ _ _ => trivial, fun _ _ _ _ => rfl⟩

end VorticityPreparation.LayerGeneration.Phys.LP

end

end OAI.MathematicalPhysics.NavierStokes
