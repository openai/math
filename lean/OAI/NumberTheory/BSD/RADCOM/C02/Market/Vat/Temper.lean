module
public import OAI.NumberTheory.BSD.RADCOM.C02.Market.Vat.Harvest
public import OAI.NumberTheory.BSD.RADCOM.C02.Market.Vat.Formula
public import OAI.NumberTheory.BSD.RADCOM.C02.Market.Vat.Sample

/-!
# Peaks through sample limits, tickets

Two ways of computing a ticket (= price at fixed replication
and mesh): mean of sample limits, or temperature limit of panel
means. The latter passes product formula. Uniform bounds for
disintegration follow from cold upper at just one sample.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Rostrum.Winery

open OAI.NumberTheory.RankCircuits Aero XCfg
open Filter Topology

variable {K α : Type} [Field K] [NumberField K] {D : Deck} {B : TPM.Board D K}
variable {u : Ultrafilter ℕ+} {v : Flavor K}
variable (T : TPM.Table B u)

lemma sample_map (s : TPM.Sample B u v) : s.f.toFilter.map Sigma.fst = u.toFilter :=
  congrArg Ultrafilter.toFilter s.fst

lemma sample_fst (s : TPM.Sample B u v) : Tendsto Sigma.fst s.f.toFilter u := (sample_map s).le

include T in
lemma sample_temp (s : TPM.Sample B u v) : Tendsto Sigma.fst s.f.toFilter atTop :=
  (sample_fst s).mono_right T.cofinal

variable (B) in
def basePanel (t : ℕ+) : B.Panel .cold t := Classical.choice (B.μ .cold t).nonempty

def baseSample : TPM.Sample B u .cold := Classical.choice (T.mean .cold).nonempty

lemma interval_limit {I : Type*} (f : Ultrafilter I) {g : I → ℝ} {a b}
    (h : ∀ᶠ i in f.toFilter, g i ∈ Set.Icc a b) :
    Tendsto g f.toFilter (𝓝 (limUnder f.toFilter g)) := by
  obtain ⟨c,-,hc⟩ := isCompact_Icc.ultrafilter_le_nhds (f.map g) (le_principal_iff.mpr h)
  exact tendsto_nhds_limUnder ⟨c,hc⟩

variable [Finite α] (M : Mesh)

def pour (n : ℕ) (s : TPM.Sample B u v) (x : XCfg D.S K α) : ℝ :=
  limUnder s.f.toFilter fun i => high M n i.2 x

/-- Ticket = mean of sample limits. -/
def bill (n : ℕ) (v : Flavor K) (x : XCfg D.S K α) : ℝ :=
  (T.mean v).avg fun s => pour M n s x

variable [TPM.Buckets] [Nonempty α] {x : XCfg D.S K α} {n : ℕ} (hn : 0 < n)
include hn T

private lemma envelope (hx : x.Valid) (v : Flavor K) :
    ∃ C, ∀ᶠ t in u.toFilter, ∀ p : B.Panel v t, high M n p x ∈ Set.Icc 0 C := by
  let s := baseSample T
  let a := (coldRep s).price x
  have c : ∀ᶠ t in u.toFilter, high M n (basePanel B t) x ≤ a+1 := by
    rw [← sample_map s, eventually_map]
    filter_upwards [eventually_map.mp ((coldRep s).peak_below M hn hx (lt_add_one a))]
      with i h
    rw [high_same M hn hx _ i.2, high_cold]
    exact h.le
  cases v with
  | cold =>
    exact ⟨a+1,c.mono fun _ h p =>
      ⟨high_nn M hn hx p,(high_same M hn hx p _).le.trans h⟩⟩
  | fin v =>
    exact ⟨a+1,c.mono fun _ h p =>
      ⟨high_nn M hn hx p,(high_fin_le M hn hx _ v p).trans h⟩⟩
  | arch σ =>
    obtain ⟨δ,t,h⟩ := high_arch_le B M hn hx
    refine ⟨a+1+((fees M).total x+1),?_⟩
    filter_upwards [c, (t.mono_left T.cofinal).eventually_le_const (lt_add_one _)]
      with i g d p
    exact ⟨high_nn M hn hx p, (h i _ σ p).trans (add_le_add g d)⟩

lemma pour_spec (hx : x.Valid) (s : TPM.Sample B u v) :
    Tendsto (fun i => high M n i.2 x) s.f.toFilter (𝓝 (pour M n s x)) := by
  obtain ⟨C,h⟩ := envelope T M hn hx v
  exact interval_limit _ (((sample_fst s).eventually h).mono fun i g => g i.2)

lemma pour_bounded (hx : x.Valid) (v : Flavor K) :
    Mean.Bounded (fun s : TPM.Sample B u v => pour M n s x) := by
  obtain ⟨C,h⟩ := envelope T M hn hx v
  refine ⟨C,fun s => ?_⟩
  obtain ⟨lo,hi⟩ := isClosed_Icc.mem_of_tendsto (pour_spec T M hn hx s)
    (((sample_fst s).eventually h).mono fun i g => g i.2)
  rwa [abs_of_nonneg lo]

lemma bill_limit (hx : x.Valid) (v : Flavor K) :
    Tendsto (fun t => (B.μ v t).avg (fun p => high M n p x))
      u.toFilter (𝓝 (bill T M n v x)) := by
  obtain ⟨C,h⟩ := envelope T M hn hx v
  refine T.disintegrate v (fun i => high M n i.2 x) ⟨C, h.mono fun t g p => ?_⟩
  simpa [abs_of_nonneg (g p).1] using (g p).2

lemma bill_nn (hx : x.Valid) (v : Flavor K) : 0 ≤ bill T M n v x :=
  (T.mean v).ge_const (pour_bounded T M hn hx v)
    (fun s => ge_of_tendsto' (pour_spec T M hn hx s) (fun i => high_nn M hn hx i.2))

lemma bill_cold_limit (hx : x.Valid) :
    Tendsto (fun t => high M n (basePanel B t) x) u.toFilter (𝓝 (bill T M n .cold x)) := by
  apply (bill_limit T M hn hx .cold).congr
  intro t
  exact (congrArg _ (funext fun p => high_same M hn hx p (basePanel B t))).trans ((B.μ .cold t).const _)

lemma bill_cold_sample (hx : x.Valid) (s : TPM.Sample B u .cold) :
    Tendsto (fun i => (naJar (Aero.Inner.cold B.σ₀) M n i).peak x) (coldRep s).f
      (𝓝 (bill T M n .cold x)) := by
  refine tendsto_map'_iff.mpr (((bill_cold_limit T M hn hx).comp (sample_fst s)).congr fun i =>
    (high_same M hn hx _ i.2).trans (high_cold ..))

lemma pour_hot_sample (hx : x.Valid) {v : FinPlace K} (s : TPM.Sample B u (.fin v)) :
    Tendsto (fun i => (naJar (Aero.Inner.fin v.2) M n i).peak x) (hotRep s).f
      (𝓝 (pour M n s x)) :=
  tendsto_map'_iff.mpr ((pour_spec T M hn hx s).congr fun _ => high_fin ..)

lemma bill_scale (hx : x.Valid) {a : ℝ} (ha : 0 < a) :
    bill T M n .cold (scale a x) = a * bill T M n .cold x :=
  tendsto_nhds_unique_of_eventuallyEq (bill_cold_limit T M hn (hx.scale ha.le))
    ((bill_cold_limit T M hn hx).const_mul a) (.of_forall fun _ => high_scale M hn hx _ _ ha)

lemma pour_hot_le (hx : x.Valid) {v : FinPlace K} (s : TPM.Sample B u (.fin v)) :
    pour M n s x ≤ bill T M n .cold x :=
  le_of_tendsto_of_tendsto' (pour_spec T M hn hx s)
    ((bill_cold_limit T M hn hx).comp (sample_fst s)) (fun i => high_fin_le M hn hx _ v i.2)

lemma bill_arch_le (hx : x.Valid) (σ : Arch K) :
    bill T M n (.arch σ) x ≤ bill T M n .cold x + (fees M).total x := by
  obtain ⟨δ,t,h⟩ := high_arch_le B M hn hx
  exact le_of_tendsto_of_tendsto' (bill_limit T M hn hx _)
    ((bill_cold_limit T M hn hx).add (t.mono_left T.cofinal))
    (fun j => (B.μ _ _).le_const (high_bounded B M hn hx _ _) (h j _ σ))

lemma bill_pf (hx : x.Valid) (s : Finset (FinPlace K)) :
    ∑ v ∈ s, (bill T M n .cold x - bill T M n (.fin v) x) ≤
      ∑ σ, (bill T M n (.arch σ) x - bill T M n .cold x) := by
  have c := bill_cold_limit T M hn hx
  exact le_of_tendsto_of_tendsto'
    (tendsto_finsetSum _ fun v _ => c.sub (bill_limit T M hn hx (.fin v)))
    (tendsto_finsetSum _ fun σ _ => (bill_limit T M hn hx (.arch σ)).sub c)
    (fun t => high_pf B M hn hx s (basePanel B t))

lemma bill_cold_upper (hx : x.Valid) (s : TPM.Sample B u .cold) :
    bill T M n .cold x ≤ (coldRep s).price x :=
  le_of_forall_gt_imp_ge_of_dense fun _ h =>
    le_of_tendsto (bill_cold_sample T M hn hx s)
      (((coldRep s).peak_below M hn hx h).mono fun _ g => g.le)

lemma pour_hot_upper (hx : x.Valid) {v : FinPlace K} (s : TPM.Sample B u (.fin v)) :
    pour M n s x ≤ (hotRep s).price x :=
  le_of_forall_gt_imp_ge_of_dense fun _ h =>
    le_of_tendsto (pour_hot_sample T M hn hx s)
      (((hotRep s).peak_below M hn hx h).mono fun _ g => g.le)

omit hn

lemma cold_return (hx : x.Valid) (s : TPM.Sample B u .cold) :
    Tendsto (fun n => bill T standard n .cold x) atTop (𝓝 ((coldRep s).price x)) :=
  (coldRep s).return_peak standard hx (Tracking.cold _ rfl hx.good) _
    fun _ h => bill_cold_sample T standard h hx s

lemma hot_le_cold (hx : x.Valid) {v : FinPlace K} (s : TPM.Sample B u (.fin v))
    (c : TPM.Sample B u .cold) :
    (hotRep s).price x ≤ (coldRep c).price x := by
  obtain ⟨r,h⟩ := (Tracking.large (Aero.Inner.fin v.2) hx.good).exists
  apply le_of_tendsto ((hotRep s).return_peak _ hx h _
    fun _ hn => pour_hot_sample T _ hn hx s)
  exact (eventually_gt_atTop 0).mono fun _ hn =>
    (pour_hot_le T _ hn hx s).trans (bill_cold_upper T _ hn hx c)

end OAI.NumberTheory.BSD.RADCOM.Rostrum.Winery
