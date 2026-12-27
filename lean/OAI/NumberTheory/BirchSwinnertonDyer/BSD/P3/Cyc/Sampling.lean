module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Cyc.Potential
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Profile

/-!
# Sampling profiles

A homogeneous sample uses one chart and one Frobenius mesh throughout.
Its label multiset is treated as approximating a measure in y-weight
(`beta`) per atom. Thus the limiting density is h divided by the
degree scale. Testing is on locally constant functions invariant under
the right stabilizer of the chart.

For interlacing it is convenient to phrase the approximation using
filters. Sufficiently late means on a sufficiently fine mesh, supported
correctly, with sufficiently close integral on finitely many tests.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Cyc
open WeilGroup Topology Filter MeasureTheory

section Multiset
variable {α β M : Type*} [CommMonoid M]

@[to_additive ms] def mp (s : Multiset α) (f : α → M) : M := (s.map f).prod

@[to_additive (attr :=simp) ms_zero] lemma mp_zero (f : α → M) : mp 0 f = 1 := by simp [mp]

variable (s t : Multiset α) (f : α → M)

@[to_additive (attr := simp) ms_cons] lemma mp_cons (a : α) :
    mp (a ::ₘ s) f = f a * mp s f := by simp [mp]

@[to_additive (attr := simp) ms_add] lemma mp_add :
    mp (s + t) f = mp s f * mp t f := by simp [mp]

@[to_additive ms_map] lemma mp_map (h : α → β) (g : β → M) :
    mp (s.map h) g = mp s (fun i => g (h i)) := by simp [mp]

@[to_additive ms_bind] lemma mp_bind (h : α → Multiset β) (g : β → M) :
    mp (s.bind h) g = mp s (fun i => mp (h i) g) := by
  rw [mp, Multiset.map_bind, Multiset.prod_bind]; rfl

@[to_additive ms_val] lemma mp_val (u : Finset α) :
    mp u.val f = ∏ i ∈ u, f i := rfl

@[to_additive ms_rep] lemma mp_rep (a : α) (n : ℕ) :
    mp (Multiset.replicate n a) f = f a ^ n := by simp [mp]

@[to_additive ms_nsmul] lemma mp_nsmul (n : ℕ) :
    mp (n • s) f = mp s f ^ n := by rw [mp, Multiset.map_nsmul, Multiset.prod_nsmul]; rfl

@[to_additive ms_sum] lemma mp_sum (u : Finset β) (t : β → Multiset α) :
    mp (∑ i ∈ u, t i) f = ∏ i ∈ u, mp (t i) f := by
  classical
  induction u using Finset.induction_on <;> simp_all

@[to_additive ms_const] lemma mp_const (a : M) :
    mp s (fun _ => a) = a ^ s.card := by
  induction s using Multiset.induction_on <;> simp_all [pow_succ']

@[to_additive ms_smul] lemma mp_pow (n : ℕ) :
    mp s (fun i => f i ^ n) = mp s f ^ n := Multiset.prod_map_pow

@[to_additive map_ms] lemma map_mp {N F : Type*} [CommMonoid N] [FunLike F M N]
    [MonoidHomClass F M N] (g : F) : g (mp s f) = mp s (fun i => g (f i)) :=
  (s.prod_hom' g f).symm

variable {s f}

@[to_additive ms_congr] lemma mp_congr {g : α → M} (h : ∀ i ∈ s, f i = g i) :
    mp s f = mp s g := congrArg Multiset.prod (Multiset.map_congr rfl h)

lemma ms_nonneg {g : α → ℝ} (h : ∀ i ∈ s, 0 ≤ g i) : 0 ≤ ms s g := by
  apply Multiset.sum_nonneg
  simpa

lemma ms_mul_const (s : Multiset α) (g : α → ℝ) (a : ℝ) :
    ms s (fun i => g i * a) = ms s g * a := Multiset.sum_map_mul_right

lemma ms_filter (s : Multiset α) (g : α → ℝ) (U : Set α) [DecidablePred (· ∈ U)] :
    ms (s.filter (· ∈ U)) g = ms s (U.indicator g) := by
  induction s using Multiset.induction_on with
  | empty => simp
  | @cons a s ih =>
      by_cases m : a ∈ U <;> simp [m, ih]

end Multiset

variable {p : Nat.Primes}

lemma image_finite {α β : Type*} [TopologicalSpace α] {s : Set α} (hs : IsCompact s)
    {f : α → β} (hf : IsLocallyConstant f) : (f '' s).Finite := by
  have := isCompact_iff_compactSpace.mp hs
  rw [Set.image_eq_range]
  exact (hf.comp_continuous continuous_subtype_val).range_finite

lemma loc_deg : IsLocallyConstant (@deg p) :=
  (IsLocallyConstant.iff_continuous _).mpr continuous_deg

lemma scale_add (m n) : scale p (m+n) = scale p m * scale p n := by
  rw [scale, neg_add, zpow_add₀ (zero_lt_one.trans (p_gt p)).ne']; rfl

lemma tendsto_scale : Tendsto (scale p) atTop (𝓝 0) := by
  unfold scale
  simp only [ zpow_neg]
  apply Tendsto.inv_tendsto_atTop
  apply (zpow_right_strictMono₀ (p_gt p)).monotone.tendsto_atTop_atTop
  intro b
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt b (p_gt p)
  exact ⟨n, by simpa using hn.le⟩

@[ext] structure Sample (p : Nat.Primes) where
  n : ℤ
  labels : Multiset (WeilGroup p)

section
variable (h : EdgeProfile p)

def rho (g : WeilGroup p) : ℝ := h g / scale p g.deg

def moment (f : WeilGroup p → ℝ) := ∫ g, rho h g * f g

lemma rho_nonneg (g) : 0 ≤ rho h g := div_nonneg (h.nonneg _) (scale_pos _).le

lemma integrable_rho_mul {f : WeilGroup p → ℝ} (hf : IsLocallyConstant f) :
    Integrable (fun g => rho h g * f g) := by
  have hl : IsLocallyConstant (rho h) := h.loc.div (loc_deg.comp (scale p))
  refine (hl.continuous.mul hf.continuous).integrable_of_hasCompactSupport
    (.of_support_subset_isCompact h.compact fun g m e => m ?_)
  simp [rho, e]

lemma integrable_rho : Integrable (rho h) := by
  simpa using integrable_rho_mul h (.const 1)

lemma moment_scale (f : WeilGroup p → ℝ) {t : ℝ} (ht : 0 ≤ t) :
    moment (h.scale t) f = t * moment h f := by
  simp [moment, rho, h.scale_apply ht, mul_div_assoc, mul_assoc, integral_const_mul]

end

def Sample.On (s : Sample p) (h : EdgeProfile p) := ∀ g ∈ s.labels, g ∈ h.support

namespace Chart

variable (A : Chart p)

def beta (n : ℤ) := A.wt * scale p n

lemma beta_pos (n) : 0 < A.beta n := mul_pos A.pos (scale_pos _)

lemma tendsto_beta : Tendsto A.beta atTop (𝓝 0) := by
  unfold beta
  simpa using tendsto_scale (p := p) |>.const_mul A.wt

def emp (s : Sample p) (f : WeilGroup p → ℝ) := A.beta s.n * ms s.labels f

variable (h : EdgeProfile p)

def GoodTest (f : WeilGroup p → ℝ) := IsLocallyConstant f ∧ A.Stable f

def Close (s : Sample p) (T : Finset (WeilGroup p → ℝ)) (ε : ℝ) :=
  ∀ f ∈ T, |A.emp s f - moment h f| < ε

private theorem basis : IsBasis
    (fun x : Finset (WeilGroup p → ℝ) × ℝ × ℤ =>
      (∀ f ∈ x.1, A.GoodTest f) ∧ 0 < x.2.1)
    (fun x => {s | x.2.2 ≤ s.n ∧ s.On h ∧ A.Close h s x.1 x.2.1}) := by
  classical
  constructor
  · exact ⟨(∅,1,0), by simp⟩
  rintro ⟨T,ε,n⟩ ⟨U,δ,m⟩ ⟨hT,hε⟩ ⟨hU,hδ⟩
  refine ⟨(T ∪ U, min ε δ, max n m), ⟨?_, lt_min hε hδ⟩, ?_⟩
  · exact fun f hf => (Finset.mem_union.mp hf).elim (hT f) (hU f)
  rintro s ⟨hs,ho,hc⟩
  obtain ⟨hn,hm⟩ := max_le_iff.mp hs
  exact ⟨⟨hn,ho,fun f hf => (lt_min_iff.mp (hc f (Finset.mem_union_left _ hf))).1⟩,
    ⟨hm,ho,fun f hf => (lt_min_iff.mp (hc f (Finset.mem_union_right _ hf))).2⟩⟩

@[no_expose] def sampling : Filter (Sample p) := (basis A h).filter

lemma eventually_sampling {P : Sample p → Prop} :
    (∀ᶠ s in A.sampling h, P s) ↔
      ∃ T, (∀ f ∈ T, A.GoodTest f) ∧ ∃ ε : ℝ, 0 < ε ∧
        ∃ n : ℤ, ∀ s, n ≤ s.n → s.On h → A.Close h s T ε → P s := by
  rw [sampling, (basis A h).hasBasis.eventually_iff]
  constructor
  · rintro ⟨⟨T,ε,n⟩,⟨hT,hε⟩,H⟩
    exact ⟨T,hT,ε,hε,n,fun _ h k l => H ⟨h,k,l⟩⟩
  · rintro ⟨T,hT,ε,hε,n,H⟩
    exact ⟨(T,ε,n),⟨hT,hε⟩,fun s ⟨h,k,l⟩ => H s h k l⟩

lemma mesh : Tendsto Sample.n (A.sampling h) atTop :=
  tendsto_atTop.2 fun n => (A.eventually_sampling h).mpr
    ⟨∅, by simp, 1, one_pos, n, fun _ hn _ _ => hn⟩

lemma eventually_on : ∀ᶠ s in A.sampling h, s.On h :=
  (A.eventually_sampling h).mpr ⟨∅, by simp, 1, one_pos, 0, fun _ _ ho _ => ho⟩

lemma eventually_close {T} (hT : ∀ f ∈ T, A.GoodTest f) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ s in A.sampling h, A.Close h s T ε :=
  (A.eventually_sampling h).mpr ⟨T,hT,ε,hε,0,fun _ _ _ hc => hc⟩

lemma test {f} (hf : A.GoodTest f) :
    Tendsto (fun s => A.emp s f) (A.sampling h) (𝓝 (moment h f)) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [A.eventually_close h (T := {f}) (by simpa) hε] with s hs
  exact hs f (Finset.mem_singleton_self f)

lemma sample {α : Type*} {l : Filter α} {s : α → Sample p}
    (hm : Tendsto (fun i => (s i).n) l atTop) (ho : ∀ᶠ i in l, (s i).On h)
    (ht : ∀ f, A.GoodTest f → Tendsto (fun i => A.emp (s i) f) l (𝓝 (moment h f))) :
    Tendsto s l (A.sampling h) := by
  apply tendsto_iff_forall_eventually_mem.mpr
  intro S hS
  obtain ⟨T,hT,ε,hε,n,H⟩ := (A.eventually_sampling h).mp hS
  have hc : ∀ᶠ i in l, A.Close h (s i) T ε :=
    (eventually_all_finset T).mpr fun f hf => Metric.tendsto_nhds.mp (ht f (hT f hf)) ε hε
  filter_upwards [hm.eventually (eventually_ge_atTop n), ho, hc] with i a b c
  exact H _ a b c

lemma stable_deg : A.Stable deg := fun _ hg _ => by simp [hg.1]

lemma degree_test (u : ℤ → ℝ) : A.GoodTest (fun g => u g.deg) :=
  ⟨loc_deg.comp _, fun _ hg _ => congrArg u (A.stable_deg _ hg _)⟩

lemma stable_profile : ∀ᶠ B : Chart p in atTop, B.Stable h :=
  eventually_stable h.loc h.compact

variable {A h}

lemma Stable.support (hh : A.Stable h) : A.Stable (· ∈ h.support) :=
  fun g hg x => by simp [h.mem_support, hh _ hg _]

lemma Stable.rho (hh : A.Stable h) : A.Stable (Cyc.rho h) :=
  fun g hg x => by rw [Cyc.rho,Cyc.rho,hh _ hg,A.stable_deg _ hg]

lemma Stable.scale (hh : A.Stable h) (a : ℝ) : A.Stable (h.scale a) :=
  fun _ hg x => congrArg (max a 0 * ·) (hh _ hg x)

end Chart

variable {A B : Chart p} {h : EdgeProfile p}

lemma integral_right (f : WeilGroup p → ℝ) (g) : ∫ x, f (x*g) = ∫ x, f x := by
  have := volume_right (p := p)
  exact (measurePreserving_mul_right volume g).integral_comp
    (Homeomorph.mulRight g).measurableEmbedding _

/-- Y alignment lowers the mesh by degree, transporting the measure by
right translation and increasing its y-weight by p^(degree). -/
def Sample.align (s : Sample p) (g : WeilGroup p) : Sample p :=
  ⟨s.n + (-g.deg), s.labels.map (· * g)⟩

lemma moment_align (g : WeilGroup p) (f : WeilGroup p → ℝ) :
    moment (h.align g) f = scale p (-g.deg) * moment h (fun x => f (x*g)) := by
  rw [moment, moment, ← integral_right _ g, ← integral_const_mul]
  congr; ext x
  rw [rho,rho,deg_mul,EdgeProfile.align_apply,mul_inv_cancel_right,scale_add]
  have e : scale p (-g.deg) = (scale p g.deg)⁻¹ := by rw [scale,zpow_neg]; rfl
  rw [e]
  ring

lemma stable_align (hh : A.Stable h) (g : WeilGroup p) :
    (A.translate g⁻¹).Stable (h.align g) := by
  intro i hi x
  simpa [mul_assoc] using hh _ ((A.translate_H _ _).mp hi) (x*g⁻¹)

lemma tendsto_align (g : WeilGroup p) :
    Tendsto (fun s => Sample.align s g) (A.sampling h)
      ((A.translate g⁻¹).sampling (h.align g)) := by
  refine Chart.sample _ _ (tendsto_atTop_add_const_right _ _ (A.mesh h)) ?_ (fun f hf => ?_)
  · filter_upwards [A.eventually_on h] with s hs x hx
    obtain ⟨y,hy,rfl⟩ := Multiset.mem_map.mp hx
    rw [EdgeProfile.mem_support, EdgeProfile.align_apply, mul_inv_cancel_right]
    exact h.mem_support.mp (hs y hy)
  have htest : A.GoodTest (fun x => f (x*g)) := by
    refine ⟨hf.1.comp_continuous (continuous_id.mul continuous_const), fun i hi x => ?_⟩
    have hi' : g⁻¹*i*g ∈ (A.translate g⁻¹).H := by simp [A.translate_H, mul_assoc, hi]
    simpa [mul_assoc] using hf.2 _ hi' (x*g)
  rw [moment_align]
  refine ((A.test h htest).const_mul _).congr' (Eventually.of_forall fun s => ?_)
  simp only [Sample.align, Chart.emp, Chart.beta, Chart.translate_wt, ms_map, scale_add]
  ring

section Restrict
open TopologicalSpace Classical
variable {V : Clopens (WeilGroup p)}

def Sample.restrict (s : Sample p) (V : Clopens (WeilGroup p)) : Sample p :=
  ⟨s.n, s.labels.filter (· ∈ (V : Set _))⟩

lemma Sample.restrict_add_compl (s : Sample p) (V : Clopens (WeilGroup p)) :
    (s.restrict V).labels + (s.restrict Vᶜ).labels = s.labels := by
  unfold Sample.restrict
  convert! Multiset.filter_add_not (fun g => g ∈ (V : Set _)) s.labels using 2
  exact Multiset.filter_congr (fun _ _ => Iff.rfl)

lemma tendsto_restrict (he : A.Stable (h.restrict V)) :
    Tendsto (fun s => Sample.restrict s V) (A.sampling h) (A.sampling (h.restrict V)) := by
  let U := (h.restrict V).support
  have hU (x) : x ∈ U ↔ x ∈ V ∧ x ∈ h.support := by
    rw [show U = _ from h.support_restrict V]; rfl
  refine A.sample _ (A.mesh h) ?_ (fun f hf => ?_)
  · filter_upwards [A.eventually_on h] with s hs x hx
    obtain ⟨hx,hm⟩ := Multiset.mem_filter.mp hx
    exact (hU x).mpr ⟨hm, hs _ hx⟩
  have ht : A.GoodTest (U.indicator f) := by
    refine ⟨EdgeProfile.loc_indicator hf.1 (h.restrict V).clopen,fun i hi x => ?_⟩
    simp [Set.indicator,U,he.support i hi x,hf.2 i hi x]
  have e : moment h (U.indicator f) = moment (h.restrict V) f := by
    unfold moment; congr; ext x
    by_cases hx : x ∈ U
    · simp [hx,rho,((hU x).mp hx).1]
    · simp [hx,rho,(h.restrict V).notMem_support.mp hx]
  rw [← e]
  refine (A.test h ht).congr' ?_
  filter_upwards [A.eventually_on h] with s hs
  simp only [Sample.restrict, Chart.emp, ms_filter]
  congr 1
  apply ms_congr
  intro x hx
  simp [Set.indicator, hU x, hs _ hx]

end Restrict
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Cyc
