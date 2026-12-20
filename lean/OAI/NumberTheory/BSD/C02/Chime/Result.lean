module

public import OAI.NumberTheory.BSD.C02.Chime.Outcome
public import OAI.NumberTheory.BSD.C02.Fiscal.Quote
import OAI.NumberTheory.BSD.C02.Chime.Selector
import OAI.NumberTheory.BSD.C02.Chime.Jury

/-!
# Nonarchimedean costs via finite sensor compilations

This places our nonarchimedean costs in the interface for Fiscal extension,
in particular expressing them as limits from finite price systems
(with means for the finite places). This holds for any compilation at each
cutoff and temperature; uniform bounds over price samples. At cold prices,
the one-sided approximation also allows arbitrary nonnegative penalties.

Using Fiscal extension we obtain Result.
-/

noncomputable section

open OAI.NumberTheory.RankCircuits hiding Config
open Bose Aero Filter OAI.NumberTheory.ExtendedRiemannHypothesis

namespace OAI.NumberTheory.BSD.C02.Chime

open Mill

section
variable {K L α : Type} [Field K] [Field L]
local notation "Tab" => Config (Objects.cash K) scene K

namespace Counter
variable [Finite α] [Nonempty α]
variable (R : Counter L) {σ : K →+* L} {t M : ℕ+} {x : Config (Objects.cash K) scene K α}
    {D : Device Site (α → L)}

omit [Nonempty α] in
private lemma upper (h : Compiles {0} t M σ x D) :
    R.make D ≤ R.basket σ t x := by
  refine Compiles.rec (motive:=fun x D _ => R.make D ≤ R.basket σ t x) ?_ ?_ ?_ ?_ ?_ h
  · rw [map_zero]; exact le_rfl
  · intro _ _ _ _ _ _ h k; rw [map_add]; exact (mint_prod ..).le.trans (add_le_add h k)
  · intros; rw [make_record,basket_record]
  · intro z lam hl
    obtain rfl := Set.mem_singleton_iff.mp hl
    rw [basket_sensor]
    exact Lens.restriction ..
  · intro; rw [basket_invoice]

omit [Nonempty α] in
private lemma tally {s : Set ℝ} (h : Compiles s t M σ x D) (δ : ℝ)
    (hs : ∀ z ∈ x.sensors, ∀ lam ∈ s,
      R.make (Lens.full σ t z 0) ≤ R.make (Lens.device σ t M z lam) + coin δ) :
    R.basket σ t x ≤ R.make D + coin (x.sensors.card * δ) := by
  induction h with
  | zero => simp
  | add _ _ h k =>
    rw [map_add,make,mint_prod,Mill.Config.sensors_add,Multiset.card_add,Nat.cast_add,add_mul,map_add,
      add_add_add_comm]
    exact add_le_add (h (fun _ hz => hs _ (Multiset.mem_add.mpr (.inl hz))))
      (k (fun _ hz => hs _ (Multiset.mem_add.mpr (.inr hz))))
  | record => simp [basket_record,make_record]
  | sensor z hl =>
    rw [basket_sensor,Mill.Config.sensors_sensor,Multiset.card_singleton,Nat.cast_one,one_mul]
    exact hs z (by simp) _ hl
  | matrix => simp [basket_invoice]

private def Allows (s : Set ℝ) :=
  ∀ lam ∈ s, 0 ≤ lam ∧ (lam = 0 ∨ ∀ a, Real.log (R.v a) = 0)

private lemma lower (p : Nat.Primes) (σ : K →+* L) (hx : x.Good) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ M in atTop, ∀ t (R : Counter L), Lens.Residue R p → ∀ s, R.Allows s →
      ∀ D, Compiles s t M σ x D → R.basket σ t x ≤ R.make D + coin ε := by
  classical
  let δ := ε / (x.sensors.card + 1)
  have hd : 0 < δ := by unfold δ; positivity

  have h : ∀ᶠ M in atTop, ∀ z ∈ x.sensors.toFinset, ∀ t (R : Counter L), Lens.Residue R p →
      ∀ lam, 0 ≤ lam →
        R.make (Lens.full σ t z lam) ≤ R.make (Lens.device σ t M z lam) + coin δ :=
    (eventually_all_finset _).mpr (fun z hz =>
      Lens.cutoff σ p (hx.1 z (Multiset.mem_toFinset.mp hz)) hd)
  filter_upwards [h] with M h t R hr s hs D hD
  refine (R.tally hD δ ?_).trans (add_le_add le_rfl (coin_mono ?_))
  · intro z hz lam hl
    refine le_trans ?_ (h z (Multiset.mem_toFinset.mpr hz) t R hr lam (hs _ hl).1)
    rcases (hs _ hl).2 with rfl | hc
    · exact le_rfl
    · exact Lens.penalty R σ t hc (hx.1 z hz) (hs _ hl).1
  · unfold δ
    rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
    linarith

private lemma price (p : Nat.Primes) (σ : K →+* L) (hx : x.Good) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ M in atTop, ∀ t (R : Counter L), Lens.Residue R p → ∀ s, R.Allows s →
      ∀ D, Compiles s t M σ x D →
      ∀ b : ℝ, ↑b = cost (R.basket σ t x) →
      b - ε ≤ readPrice R.P D ∧ (s = {0} → readPrice R.P D ≤ b) := by
  filter_upwards [lower p σ hx he] with M h t R hr s hs D hD b hb
  have l := cost_mono (h t R hr s hs D hD)
  rw [← hb, cost_coin] at l
  have eq : ↑(readPrice R.P D) = cost (R.make D) := by
    rw [show readPrice R.P D = (cost (R.make D)).toReal by rw [make,cost_mint]; rfl]
    refine EReal.coe_toReal ?_ (fun g => by simp [g] at l)
    rw [make,cost_mint]
    have := hD.finite
    exact R.P.sector_ne_top D.loc D.w (fun i => readAll α (D.val i))
  refine ⟨sub_le_iff_le_add.mpr ?_, ?_⟩
  · rwa [← EReal.coe_le_coe_iff, EReal.coe_add,eq]
  · rintro rfl
    rw [← EReal.coe_le_coe_iff,eq,hb]
    exact cost_mono (R.upper hD)

end Counter

variable [Finite α] [Nonempty α] {I : ℕ+ → Type}

private lemma Jury.estimates {q : Quote K} {σ : K →+* L} {m : ∀ t, Mean (I t)}
    {r : ∀ t, I t → Counter L} {l : L → ℝ} (J : Jury q σ m r l)
    (p : Nat.Primes) (hp : ∀ t i, Lens.Residue (r t i) p)
    {x : Tab α} (hx : x.Valid) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ M in atTop, ∀ᶠ t in divF, ∀ D, Compiles {0} t M σ x D →
      |(m t).avg (fun i => readPrice (r t i).P D) - q.cost x| ≤ ε := by
  filter_upwards [Counter.price p σ hx.good (half_pos he)] with M h
  have j := J.judge hx
  filter_upwards [j.good,(Metric.tendsto_nhds.mp j.lim _ (half_pos he))]
    with t g ht D hD
  have allow (i) : (r t i).Allows {0} := by
    intro lam hl; obtain rfl := Set.mem_singleton_iff.mp hl
    exact ⟨le_rfl,.inl rfl⟩
  have a (i) := h t _ (hp t i) _ (allow i) D hD _ (g.1 i)
  have b := g.2.sub (.const (ε/2))
  have c := b.sandwich g.2 (fun i => (a i).1) (fun i => (a i).2 rfl)
  have l := (m t).mono b c (fun i => (a i).1)
  have u := (m t).mono c g.2 (fun i => (a i).2 rfl)
  rw [Mean.sub, Mean.const] at l
  rw [Real.dist_eq,abs_lt] at ht
  rw [abs_le]; constructor <;> linarith

end

open Mill.Config
variable {F : NF} (R : Rot.PF F)

private def opinion : Flavor F → Quote F
| .cold => R.cold.offer
| .fin v => R.finQuote v
| .arch _ => R.cold.offer

private lemma opinion_laws {v} (hv : Flavor.NA v) : (opinion R v).Laws := by
  cases hv with
  | cold => exact (cold_jury R.cold singleton).laws
  | fin => exact (hot_jury R _ _).laws

private def report : QReport F where
  cost v := (opinion R v).cost
  nonneg hv := (opinion_laws R hv).nonneg
  prod hv := (opinion_laws R hv).prod
  pull hv := (opinion_laws R hv).pull
  mono hv := (opinion_laws R hv).mono
  free hv := (opinion_laws R hv).free
  shift hv := (opinion_laws R hv).shift
  convex hv := (opinion_laws R hv).convex
  move hv := (opinion_laws R hv).move
  diag hv := (opinion_laws R hv).diag
  pair hv := (opinion_laws R hv).pair
  copy hv := (opinion_laws R hv).copy
  held_sensor hv := (opinion_laws R hv).held_sensor
  mask_zero hv := (opinion_laws R hv).mask_zero
  collapsed hv := (opinion_laws R hv).collapsed
  scale := cold_scales R.cold

private lemma residue_cold :
    Lens.Residue R.cold.toNA.counter ⟨2,Nat.prime_two⟩ :=
  fun k hk => trivAV_eq_one (by
    intro h; exact hk ((Nat.cast_eq_zero.mp h).symm ▸ dvd_zero _))

private lemma residue_hot (p : Nat.Primes) (t) (P : Rot.Hot p t) :
    Lens.Residue P.counter p := by
  intro k hk
  change ‖(k : Cp p)‖ ^ ((t : ℝ)⁻¹) = 1
  rw [← map_natCast (algebraMap ℚ_[p.val] (Cp p)) k, norm_algebraMap',
    Padic.norm_natCast_eq_one_iff.mpr (p.prop.coprime_iff_not_dvd.mpr hk),
    Real.one_rpow]

private lemma relates : (report R).Rel R where
  cold hx _ he := (cold_jury R.cold singleton).estimates _
    (fun _ _ => residue_cold R) hx he
  fin hx v _ he := (hot_jury R v (R.whole v)).estimates _
    (fun _ _ => residue_hot _ _ _) hx he
  lower := by
    intro α _ _ x hx ε he
    let p : Nat.Primes := ⟨2,Nat.prime_two⟩
    filter_upwards [Counter.price p (.id F) hx.good (half_pos he)] with M h
    let f (t) := (cost (R.cold.toNA.counter.basket (.id F) t x)).toReal
    have j := (cold_jury R.cold singleton).judge hx
    filter_upwards [j.good,j.lim.eventually (le_mem_nhds
      (sub_lt_self _ (half_pos he)))] with t g ht D hD
    change (report R).cost .cold x - ε/2 ≤ f t at ht
    have l : f t - ε/2 ≤ readPrice R.cold.price D := by
      have ah : R.cold.toNA.counter.Allows (Set.Ici 0) := by
        intro lam hl
        exact ⟨hl,.inr (fun a => by
          change Real.log (trivAV F a) = 0
          rw [trivAV_apply]; split <;> simp)⟩
      exact (h t _ (residue_cold R) _ ah D hD _ (g.1 ())).1
    linarith

private lemma as_quote (C : Costs (.cash F) scene F) (h : (report R).Agrees C)
    {v} (hv : Flavor.NA v) :
    C.toQuote v = opinion R v := by
  unfold Costs.toQuote
  change _ = Quote.mk (@Quote.cost _ _ (opinion R v))
  congr 1
  funext α _ _ x
  exact h hv x


public theorem result [Extension] : Result where
  exists_costs R := by
    obtain ⟨C,e,h⟩ := Extension.extend (relates R)
    exact ⟨C,e,as_quote R C h .cold, funext (fun _ => as_quote R C h .fin)⟩
  part := hot_part

end OAI.NumberTheory.BSD.C02.Chime
