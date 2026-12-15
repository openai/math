module

public import OAI.NumberTheory.Beal.WindowProtocol.Balance
public import OAI.NumberTheory.Beal.WindowProtocol.Quote
public import OAI.NumberTheory.Beal.WindowProtocol.Near
public import OAI.NumberTheory.Beal.PowerPrice.Loss

set_option autoImplicit false

public section
noncomputable section

namespace OAI.NumberTheory.Beal.WindowPrice.Mux
open Cone Gauss OAI.NumberTheory.Transcendence.Arith Filter Topology Asymptotic
open scoped BigOperators

variable {K X J D : Type} [Field K] [NumberField K] [Finite X] [Nonempty X]
variable [Fintype J] [Fintype D] {A : Env X} {N : ℕ} (P : Mux K A J D N)
variable {F : Type} [Field F] [CharZero F] [IsAlgClosed F]
variable {e : K →+* F} {S : System e} (Z : Zoom S)
variable [Degree.PenaltyTheory]

private lemma eventually_payable (v : FinPlace K) (hs : S.Valid) :
    ∀ᶠ T in atTop, PowerPrice.Payable Z (fun n => P.rig e 1 T true n) (P.score 1 T 0 0) P.weight := by
  filter_upwards [eventually_gt_atTop 0, P.eventually_floorScore_lt one_pos 0 0] with T hT he
  refine PowerPrice.payable Z _ _ v hs P.sector (fun _ => P.rig_typed _ _ _ _ _)
    (fun _ => height_pos one_pos hT) (fun _ => rfl)
    (P.floorScore_pos one_pos hT) P.weight_pos (fun i => ?_) he
  exact mul_div_mul_left _ _ (height_pos one_pos hT).ne'

variable [Costs]

private lemma passage (v₀ : FinPlace K) (hs : S.Valid) {V : Finset (FinPlace K)}
    {κ : ℝ} (hk : 0 < κ) (α : ℝ) (g : ∀ v, Z.Z v κ → ℝ)
    (hb : ∀ v ∈ V, Mean.Bdd (g v))
    (hg : ∀ v ∈ V, ∀ ε : ℝ, 0 < ε → ∀ᶠ T in atTop, ∀ z,
      Near (P.frozen 1 0 0 true Z T - P.warm 1 0 0 true Z z T) (g v z) ε)
    (a : (K →+* ℂ) → ℝ)
    (ha : ∀ σ, Tracks
      (fun T => P.frozen 1 (P.discount κ) (P.beta κ α σ) true Z T - P.frozen 1 0 0 true Z T)
      (a σ)) :
    ∑ v ∈ V, v.place.weight * Z.mean v κ (g v) ≤
      (𝔼 σ, a σ) + κ * ∑ i, P.weight i * PowerPrice.rate α := by
  have hl : Continuous (fun ε : ℝ => ∑ v ∈ V, v.place.weight * (Z.mean v κ (g v) - ε)) := by
    fun_prop
  have hr : Continuous (fun ε : ℝ =>
      (𝔼 σ, a σ) + ε + κ * ∑ i, P.weight i * PowerPrice.rate α) := by fun_prop
  have hl' := (hl.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  have hr' := (hr.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  simp only [sub_zero, add_zero] at hl' hr'
  apply le_of_tendsto_of_tendsto hl' hr'
  filter_upwards [self_mem_nhdsWithin] with ε hε
  obtain ⟨T, hp, hv, hσ⟩ := ((P.eventually_payable Z v₀ hs).and
    ((V.eventually_all.mpr (fun v hv => hg v hv ε hε)).and
      (eventually_all.mpr (fun σ => ha σ ε hε)))).exists
  let (b : ℝ) : Fintype (P.Assign b) := Fintype.ofFinite _
  have h := PowerPrice.pf Z _ _ hs P.weight_pos hp
    (P.tends_log_card.comp tendsto_natCast_atTop_atTop)
    (fun _ => P.rms_rig e 1 T) V hk α (fun v z => g v z - ε)
    (fun v h => (hb v h).sub (.const ε))
    (fun v h z => (hv v h z).lower)
    (fun σ => a σ + ε) (fun σ => by rw [P.shift]; exact (hσ σ).upper)
  simpa only [Mean.sub, Mean.const, Finset.expect_add_distrib, Fintype.expect_const] using h

theorem transmit (v₀ : FinPlace K) (hs : S.Valid) {V : Finset (FinPlace K)} (hc : P.Covered V)
    {κ : ℝ} (hk : 0 < κ) (g : ∀ v, Z.Z v κ → ℝ)
    (hb : ∀ v ∈ V, Mean.Bdd (g v))
    (hg : ∀ v ∈ V, ∀ ε : ℝ, 0 < ε → ∀ᶠ T in atTop, ∀ z,
      Near (P.frozen 1 0 0 true Z T - P.warm 1 0 0 true Z z T) (g v z + P.dues κ v) ε)
    (a : ℝ)
    (ha : ∀ α σ, Tracks
      (fun T => P.frozen 1 (P.discount κ) (P.beta κ α σ) true Z T - P.frozen 1 0 0 true Z T)
      (a - P.offset κ α σ)) :
    ∑ v ∈ V, v.place.weight * Z.mean v κ (g v) ≤ a + κ * P.fee := by
  refine P.payable hc hk fun α => ?_
  simpa only [Mean.add, Mean.const] using
    P.passage Z v₀ hs hk α (fun v z => g v z + P.dues κ v)
      (fun v h => (hb v h).add (.const _)) hg _ (ha α)

end OAI.NumberTheory.Beal.WindowPrice.Mux
