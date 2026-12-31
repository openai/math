module

public import OAI.ArithmeticGeometry.Langlands.Pack.NF.NumberFreeze
public import OAI.ArithmeticGeometry.Langlands.Pack.NF.Roof
public import OAI.Analysis.Langlands.Approx
import OAI.Analysis.Langlands.Growth.Tactic

/-!
# A diagonal mask

Keep those primes whose denominator letters are short or are hit
often locally. If this discards negligible mass at every fixed
threshold, obtain one mask with cheap LCM costs.
-/

@[expose] public section
noncomputable section

namespace OAI.ArithmeticGeometry.Langlands.Pack.NF
open scoped _root_.OAI.Analysis.Langlands
open Analysis.Langlands NumberTheory.Langlands

open Finset Real Filter

def lossMass (S : Mask) (Y : Ports) := mass (masked Sᶜ Y)

def Broad (S : Mask) :=
  ∀ (I : Type) (U : UFrame I) (T : I → ℝ), Huge (U.cls T) →
    Negligible (U.cls (fun i => slow (T i))) (U.cls (fun i => lossMass S (window (T i))))

variable {S : Mask} {I : Type} {U : UFrame I} {T X : I → ℝ}

theorem slow_growth (ht : Huge (U.cls T)) :
    Huge (U.cls (fun i => slow (T i))) ∧
    Subpower (U.cls T) (U.cls (fun i => slow (T i))) := by
  constructor <;> growth unfold [slow] [ht]

theorem slow_same (ht : Huge (U.cls T))
    (hx : ∀ᶠ i in U.f, T i/2 ≤ X i ∧ X i ≤ (T i)^2) :
    U.cls (fun i => slow (X i)) ≈ₙ U.cls (fun i => slow (T i)) := by
  growth +allPairs unfold [slow] [ht, hx]

theorem Broad.window_bound (h : Broad S) (r : ℝ) :
    ∀ᶠ T in atTop, lossMass S (window T) ≤ slow T ^ r := by
  apply Growth.atTopReal
  intro U _ ht
  growth [h _ U _ ht, (slow_growth ht).1]

private theorem broad_of_power (h : ∀ ε : ℝ, 0 < ε →
    ∀ᶠ T in atTop, lossMass S (window T) ≤ (slow T)^(-ε⁻¹)) : Broad S := by
  intro I U T ht
  have k := (slow_growth ht).1
  apply k.negligible_iff.mpr
  intro n
  have pos : ∀ᶠ i in U.f, 0 ≤ lossMass S (window (T i)) :=
    Eventually.of_forall fun _ => mass_nonneg _
  have low := at_large ht (h ((n:ℝ)+1)⁻¹ (by positivity))
  simp only [inv_inv] at low
  growth [k, pos, low]

private theorem diagonal (s : ℝ → Mask) (hm : Monotone s)
    (h : ∀ ε : ℝ, 0 < ε → Broad (s ε)) :
    ∃ S, Broad S ∧ ∀ ε : ℝ, 0 < ε →
      ∀ᶠ T in atTop, ∀ p ∈ masked S (window T), p ∈ s ε := by
  let bound (ε T : ℝ) := lossMass (s ε) (window T) ≤ (slow T)^(-ε⁻¹)
  let S : Mask := {p | ∀ ε : ℝ, 0 < ε → (∀ x, p ∈ window x → bound ε x) → p ∈ s ε}
  have late ε (he : 0 < ε) : ∀ᶠ T in atTop, bound ε T := (h _ he).window_bound _
  refine ⟨S,broad_of_power ?_,fun ε he => ?_⟩
  · intro ε he
    have high : ∀ᶠ T in atTop, 1 ≤ slow T := by
      apply Growth.atTopReal
      intro U _ ht
      growth [(slow_growth ht).1]
    filter_upwards [late _ he,high] with T l k
    have collect (Y : Ports) (hy : Y ⊆ masked Sᶜ (window T)) :
        ∃ δ, 0 < δ ∧ δ ≤ ε ∧ bound δ T ∧ ∀ p ∈ Y, p ∉ s δ := by
      induction Y using Finset.induction with
      | empty => exact ⟨ε,he,le_rfl,l, by simp⟩
      | @insert p Y _ ih =>
        obtain ⟨δ,d,de,b,q⟩ := ih ((subset_insert ..).trans hy)
        obtain ⟨pw,pb⟩ := mem_masked.mp (hy (mem_insert_self p Y))
        change ¬ (∀ r : ℝ, 0 < r → (∀ x, p ∈ window x → bound r x) → p ∈ s r) at pb
        push Not at pb
        obtain ⟨r,hr,g,rp⟩ := pb
        rcases le_total r δ with le|le
        · exact ⟨r,hr,le.trans de,g T pw,(forall_mem_insert _ _ _).mpr
            ⟨rp, fun p h ps => q p h (hm le ps)⟩⟩
        · exact ⟨δ,d,de,b,(forall_mem_insert _ _ _).mpr ⟨fun h => rp (hm le h),q⟩⟩
    obtain ⟨δ,d,de,b,q⟩ := collect _ (Subset.refl _)
    refine le_trans ?_ (b.trans (rpow_le_rpow_of_exponent_le k
      (neg_le_neg ((inv_le_inv₀ he d).mpr de))))
    exact mass_mono (fun p hp => mem_masked.mpr ⟨(mem_masked.mp hp).1,q p hp⟩)
  · obtain ⟨A,g⟩ := eventually_atTop.mp (late _ he)
    filter_upwards [eventually_ge_atTop (A+20)] with T h p hp
    obtain ⟨pw,ps⟩ := mem_masked.mp hp
    exact ps ε he fun x hx => g x (by linarith [(band_bounds pw).1, (band_bounds hx).2])

variable {E : Type} [Field E] [NumberField E] {t : Seq E}

theorem Broad.timely (h : Broad S) (rule : Rule (B t)) :
    Timely S (fun T => 2 * B t T) := by
  intro I U T ht
  have ht' : Huge (U.cls fun i => 2*T i) := by growth [ht]
  have k := slow_same ht (X := fun i => 2*T i) (by
    exact Eventually.and (by growth [ht]) (by growth [ht]))
  growth unfold [lossMass] [h _ U _ ht, ht, soft rule ht', k, slow_growth ht]

def dimmer (t : Seq E) (ε : ℝ) : Mask :=
  {q | ∀ i, ∀ p ∈ ((ledger t).bill i q).support, ε * stamp q ≤ stamp p →
    exp (-ε * stamp q) < mass (Tokens.hits (band (stamp q-20) (stamp q+20))
      ((ledger t).bill i) p)}

theorem dimmer_mono (t : Seq E) : Monotone (dimmer t) := by
  intro ε δ h q hq i p hp l
  exact (exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg h) (stamp_pos _).le)).trans_lt
    (hq i p hp ((mul_le_mul_of_nonneg_right h (stamp_pos _).le).trans l))

private theorem dim_cost (T ε : ℝ) (ht : 10 ≤ T) (εp : 0 < ε)
    (h : ∀ q ∈ masked S (window T), q ∈ dimmer t ε) :
    let H := B t (T+30)
    (ledger t).price (masked S (window T)) ≤ Fintype.card (Axis E) *
      ((exp (2*ε*T) + 2*H*mass (band (T-30) (T+30)) / exp (-(2*ε*T))) * H) := by
  intro H
  have hp : 0 ≤ H := zero_le_one.trans (B_one _ _)
  apply (ledger t).price_le
  intro i
  let Y := band (T-30) (T+30)
  have cheap : ∀ q ∈ Y, tariff.cost ((ledger t).bill i q) ≤ H :=
    fun _ h => (coord_cost _ _).trans (B_ge _ (band_range h))
  have sub : masked S (window T) ⊆ Y :=
    fun _ h => band_mono (by linarith) (by linarith) (mem_masked.mp h).1
  let R := band 0 (2*ε*T)
  refine (Tokens.cheap hp cheap (sup_mono sub) (exp_pos _) R ?_).trans
    (mul_le_mul_of_nonneg_right (add_le_add (band_card ..) le_rfl) hp)
  intro p py pr
  obtain ⟨q,qy,eq⟩ := Tokens.realized py
  obtain ⟨ql,qu⟩ := band_bounds (mem_masked.mp qy).1
  have le : ε*stamp q ≤ 2*ε*T := by nlinarith
  have hit := h q qy i p (Finsupp.mem_support_iff.mpr
    (eq.symm.trans_ne (Finsupp.mem_support_iff.mp py)))
    (le.trans (le_of_not_gt (fun lt => pr (mem_band.mpr ⟨(stamp_pos p).le,lt.le⟩))))
  refine ((exp_le_exp.mpr (by rw [neg_mul]; exact neg_le_neg le)).trans hit.le).trans ?_
  apply mass_mono
  intro p hp
  obtain ⟨pb,h⟩ := Tokens.mem_hits.mp hp
  exact Tokens.mem_hits.mpr ⟨band_mono (by linarith) (by linarith) pb, h⟩

theorem screen (poly : Poly (B t)) (h : ∀ ε : ℝ, 0 < ε → Broad (dimmer t ε)) :
    ∃ S, Broad S ∧ (ledger t).Cheap S := by
  obtain ⟨S,hS,sub⟩ := diagonal _ (dimmer_mono t) h
  refine ⟨S,hS,?_⟩
  intro I U T ht
  refine Ledger.subexponential ht
    (Eventually.of_forall fun _ => (ledger t).nonneg _) ?_
  intro r rp
  let ε := r/4
  let H i := B t (T i+30)
  let m i := mass (band (T i-30) (T i+30))
  have ht' : Huge (U.cls fun i => T i+30) := by growth [ht]
  have hm : Moderate (U.cls T) (U.cls H) := by
    growth [poly.moderate (fun _ => zero_le_one.trans (B_one _ _)) ht', ht]
  have large : ∀ᶠ i in U.f, 10 ≤ T i := by growth [ht]
  have mm : Moderate (U.cls T) (U.cls m) := by
    have bound : ∀ᶠ i in U.f, 0 ≤ m i ∧ m i ≤ exp 60 * (T i+30) := by
      filter_upwards [large] with i hi
      rw [show (60:ℝ) = T i+30-(T i-30) by ring]
      exact ⟨mass_nonneg _, band_mass (by linarith)⟩
    growth [ht,bound]
  have fee : ∀ᶠ i in U.f, Fintype.card (Axis E) *
      ((exp (2*ε*T i) + 2*H i*m i / exp (-(2*ε*T i))) * H i) ≤ exp (r*T i) := by
    let C : ℝ := Fintype.card (Axis E)
    have cost : Moderate (U.cls T) (U.cls (fun i => C*(1+2*H i*m i)*H i)) := by
      growth [hm,mm,ht]
    have rate : ∀ᶠ i in U.f, C*(1+2*H i*m i)*H i*exp (2*ε*T i) ≤ exp (r*T i) := by
      growth [cost,ht,rp]
    filter_upwards [rate] with i hi
    rw [exp_neg, div_inv_eq_mul]
    dsimp only [C] at hi
    exact (le_of_eq (by ring)).trans hi
  have εp : 0 < ε := by unfold ε; positivity
  filter_upwards [large, at_large ht (sub _ εp), fee] with i hi s f
  exact (dim_cost _ _ hi εp s).trans f

end OAI.ArithmeticGeometry.Langlands.Pack.NF
