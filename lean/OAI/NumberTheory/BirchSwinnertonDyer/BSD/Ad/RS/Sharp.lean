module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Depth

/-! # Sharp orders, units, and uniqueness -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.RS
open Set Filter Topology Laurent

variable {X Y : Type} [TopologicalSpace X] [Surface X]
  [TopologicalSpace Y] [Surface Y]
variable {x : X} {m n : ℤ} {f g : X → ℂ}

lemma Sharp.congr (hf : Sharp x n f) (h : f =ᶠ[𝓝[≠] x] g) : Sharp x n g :=
  ⟨hf.depth.congr h, fun hg => hf.fails (hg.congr h.symm)⟩

lemma Sharp.le_of_depth (hf : Sharp x n f) (h : Depth x m f) : m ≤ n :=
  not_lt.mp fun hlt => hf.fails (h.weaken (by omega))

lemma Sharp.unique (hf : Sharp x n f) (hg : Sharp x m f) : n = m :=
  le_antisymm (hg.le_of_depth hf.depth) (hf.le_of_depth hg.depth)

lemma sharp_iff : Sharp x n f ↔ Depth x n f ∧ ¬Depth x (n+1) f :=
  ⟨fun h => ⟨h.depth,h.fails⟩, fun h => ⟨h.1,h.2⟩⟩

lemma Sharp.add (hf : Sharp x n f) (hg : Depth x (n+1) g) : Sharp x n (f+g) := by
  refine ⟨hf.depth.add (hg.weaken (by omega)), fun h => hf.fails ?_⟩
  simpa using h.sub hg

lemma ÉtAt.sharp_comp {p : Y → X} {y : Y} (hp : ÉtAt p y) :
    Sharp y n (f ∘ p) ↔ Sharp (p y) n f := by
  simp [sharp_iff,hp.depth_comp]

section
variable {p : ℂ → ℂ}

lemma sharp_complex : Sharp 0 n p ↔ Starts n p ∧ coeff n p ≠ 0 := by
  rw [sharp_iff, depth_complex, depth_complex]
  exact and_congr_right fun h => not_congr h.step

lemma sharp_factor : Sharp 0 n p ↔ ∃ v : ℂ → ℂ,
    AnalyticAt ℂ v 0 ∧ v 0 ≠ 0 ∧ p =ᶠ[𝓝[≠] 0] fun z => z ^ n * v z := by
  rw [sharp_complex]
  constructor
  · rintro ⟨⟨v,hv,e⟩,hne⟩
    rw [coeff_congr _ e, coeff_shift, sub_self, coeff_zero hv] at hne
    exact ⟨v,hv,hne,e⟩
  · rintro ⟨v,hv,hne,e⟩
    exact ⟨⟨v,hv,e⟩, by rwa [coeff_congr _ e, coeff_shift, sub_self, coeff_zero hv]⟩

lemma sharp_zpow (n : ℤ) : Sharp (0:ℂ) n (fun z => z ^ n) :=
  sharp_factor.mpr ⟨fun _ => 1, analyticAt_const, one_ne_zero, by simp⟩

lemma sharp_id : Sharp (0:ℂ) 1 id := by simpa using! sharp_zpow 1
end

lemma sharp_chart (c : Chart X) (hc : 0 ∈ c.source) :
    Sharp (c 0) n f ↔ Sharp 0 n (f ∘ c) :=
  (c.étAt hc).sharp_comp.symm

lemma ÉtAt.sharp {p : X → ℂ} (hp : ÉtAt p x) (h0 : p x = 0) : Sharp x 1 p :=
  hp.sharp_comp (f:=id) |>.mpr (by rw [h0]; exact sharp_id)

lemma Sharp.mul (hf : Sharp x n f) (hg : Sharp x m g) : Sharp x (n+m) (f*g) := by
  obtain ⟨c,hc,rfl⟩ := exists_chart_zero x
  rw [sharp_chart c hc, sharp_factor] at hf hg ⊢
  obtain ⟨u,hu,hu0,eu⟩ := hf
  obtain ⟨v,hv,hv0,ev⟩ := hg
  refine ⟨u*v, hu.mul hv, mul_ne_zero hu0 hv0, (eu.mul ev).trans ?_⟩
  filter_upwards [self_mem_nhdsWithin] with z (hz : z ≠ 0)
  simp only [Pi.mul_apply,zpow_add₀ hz]
  ring

lemma Sharp.inv (hf : Sharp x n f) : Sharp x (-n) f⁻¹ := by
  obtain ⟨c,hc,rfl⟩ := exists_chart_zero x
  rw [sharp_chart c hc, sharp_factor] at hf ⊢
  obtain ⟨u,hu,hu0,eu⟩ := hf
  refine ⟨u⁻¹,hu.inv hu0,inv_ne_zero hu0,(eu.inv).trans ?_⟩
  exact Eventually.of_forall fun z => by simp [zpow_neg, mul_comm]

lemma Sharp.div (hf : Sharp x n f) (hg : Sharp x m g) : Sharp x (n-m) (f/g) := by
  rw [sub_eq_add_neg, div_eq_mul_inv]
  exact hf.mul hg.inv

lemma HolAt.sharp (hf : HolAt f x) (hne : f x ≠ 0) : Sharp x 0 f :=
  ⟨hf.depth, fun h => hne (hf.depth_one_iff.mp h)⟩

lemma sharp_const {a : ℂ} (ha : a ≠ 0) : Sharp x 0 (fun _ => a) := holAt_const.sharp ha

lemma Sharp.pow (hf : Sharp x n f) (k : ℕ) : Sharp x (k*n) (f^k) := by
  induction k with
  | zero => simpa using! (sharp_const (x:=x) one_ne_zero)
  | succ k ih =>
    rw [Nat.cast_succ, add_mul, one_mul, pow_succ]
    exact ih.mul hf

lemma Sharp.zpow (hf : Sharp x n f) (k : ℤ) : Sharp x (k*n) (f^k) := by
  cases k with
  | ofNat k => simpa using hf.pow k
  | negSucc k =>
    rw [show Int.negSucc k = -(↑(k+1):ℤ) by omega, neg_mul, zpow_neg, zpow_natCast]
    exact (hf.pow (k+1)).inv

lemma Sharp.eventually_ne (hf : Sharp x n f) : ∀ᶠ y in 𝓝[≠] x, f y ≠ 0 := by
  obtain ⟨c,hc,rfl⟩ := exists_chart_zero x
  rw [sharp_chart c hc, sharp_factor] at hf
  obtain ⟨u,hu,hu0,eu⟩ := hf
  rw [c.eventuallyNE hc]
  filter_upwards [eu,self_mem_nhdsWithin,
      (hu.continuousAt.eventually_ne hu0).filter_mono nhdsWithin_le_nhds]
    with z hz (hn : z ≠ 0) hu
  exact hz.trans_ne (mul_ne_zero (zpow_ne_zero n hn) hu)

lemma Sharp.not_punct_zero (hf : Sharp x n f) : ¬ f =ᶠ[𝓝[≠] x] 0 := fun e =>
  hf.fails (depth_zero.congr e.symm)

lemma Depth.div (hf : Depth x n f) (hg : Sharp x m g) : Depth x (n-m) (f/g) := by
  rw [sub_eq_add_neg, div_eq_mul_inv]
  exact hf.mul hg.inv.depth

lemma Sharp.depth_div (hg : Sharp x m g) :
    Depth x n (f/g) ↔ Depth x (n+m) f := by
  refine ⟨fun h => (h.mul hg.depth).congr ?_, fun h => by simpa using h.div hg⟩
  filter_upwards [hg.eventually_ne] with y hy using div_mul_cancel₀ _ hy

lemma Mer.sharp (hf : Mer x f) (hne : ¬ f =ᶠ[𝓝[≠] x] 0) : ∃ n, Sharp x n f := by
  obtain ⟨c,hc,rfl⟩ := exists_chart_zero x
  rw [mer_chart c hc] at hf
  rw [EventuallyEq,c.eventuallyNE hc] at hne
  obtain ⟨n,u,hu,hu0,eu,-⟩ := leading hf hne
  exact ⟨n, (sharp_chart c hc).mpr (sharp_factor.mpr ⟨u,hu,hu0,eu⟩)⟩

lemma HolAt.ét_iff (hf : HolAt f x) (h0 : f x = 0) : ÉtAt f x ↔ Sharp x 1 f := by
  refine ⟨fun h => h.sharp h0, fun h => ?_⟩
  obtain ⟨c,hc,rfl⟩ := exists_chart_zero x
  rw [sharp_chart c hc, sharp_complex] at h
  rw [← (c.étAt hc).étAt_comp_iff, étAt_complex]
  have ha := (holAt_chart c hc).mp hf
  exact ⟨ha, (coeff_one ha) ▸ h.2⟩

lemma mer_identity [T1Space X] [PreconnectedSpace X] (hf : ∀ x, Mer x f)
    (he : f =ᶠ[𝓝[≠] x] 0) (y : X) : f =ᶠ[𝓝[≠] y] 0 := by
  let A := {z : X | f =ᶠ[𝓝[≠] z] 0}
  suffices h : IsClopen A from show y ∈ A by rw [h.eq_univ ⟨x,he⟩]; trivial
  constructor
  swap
  · exact isOpen_iff_mem_nhds.mpr fun z hz => by
      rw [← pure_sup_nhdsNE]
      refine ⟨hz, ?_⟩
      filter_upwards [eventually_nhdsNE_eventually_nhds_iff.mpr hz]
        with w hw using hw.filter_mono nhdsWithin_le_nhds
  · refine isOpen_compl_iff.mp (isOpen_iff_mem_nhds.mpr fun z hz => ?_)
    rw [← pure_sup_nhdsNE]
    refine ⟨hz, ?_⟩
    obtain ⟨n,hn⟩ := (hf z).sharp hz
    filter_upwards [eventually_nhdsNE_eventually_nhds_iff.mpr hn.eventually_ne] with w hw
    have := nhdsNE_nonempty_rs w
    intro (hw' : f =ᶠ[𝓝[≠] w] 0)
    obtain ⟨_,h1,h2⟩ := ((hw.filter_mono nhdsWithin_le_nhds).and hw').exists
    exact h1 h2

lemma finite_bad {Z : Type*} [TopologicalSpace Z] {s : Set Z} (hs : IsCompact s) {P : Z → Prop}
    (h : ∀ x ∈ s, ∀ᶠ y in 𝓝[≠] x, P y) : {x ∈ s | ¬ P x}.Finite := by
  obtain ⟨t,-,ht⟩ := hs.elim_nhds_subcover (fun x => {y | y ≠ x → P y})
    (fun x hx => eventually_nhdsWithin_iff.mp (h x hx))
  refine t.finite_toSet.subset ?_
  rintro y ⟨hy,hpy⟩
  obtain ⟨x,hx,he⟩ := mem_iUnion₂.mp (ht hy)
  rwa [show y = x by exact not_ne_iff.mp (mt he hpy)]

lemma finite_not_hol {s : Set X} (hs : IsCompact s) (h : ∀ x ∈ s, Mer x f) :
    {x ∈ s | ¬ HolAt f x}.Finite :=
  finite_bad hs fun x hx => (h x hx).eventually_hol

lemma Depth.peel (hf : Depth x n f) (hg : Sharp x n g) : ∃ a : ℂ, Depth x (n+1) (f - a • g) := by
  have h : Depth x 0 (f/g) := by simpa using hf.div hg
  refine ⟨fill (f/g) x, ?_⟩
  rw [add_comm n]
  refine (h.sub_fill.mul hg.depth).congr ?_
  filter_upwards [hg.eventually_ne] with y hy
  change (f y / g y - _) * g y = f y - _ * g y
  rw [sub_mul,div_mul_cancel₀ _ hy]

lemma Sharp.of_diff (hg : Sharp x n g) {m} (h : Depth x m (f - g)) (hm : n < m) :
    Sharp x n f := by simpa using hg.add (h.weaken (by omega))

lemma sharp_prod {ι : Type*} {v : ι → X → ℂ} {a : ι → ℤ} {s : Finset ι}
    (h : ∀ i ∈ s, Sharp x (a i) (v i)) :
    Sharp x (∑ i ∈ s, a i) (∏ i ∈ s, v i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using! sharp_const (x:=x) one_ne_zero
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.prod_insert hi]
    exact (h _ (by simp)).mul (ih (fun _ hi => h _ (by simp [hi])))

lemma sharp_fun_prod {ι : Type*} {v : ι → X → ℂ} {a : ι → ℤ} {s : Finset ι}
    (h : ∀ i ∈ s, Sharp x (a i) (v i)) :
    Sharp x (∑ i ∈ s, a i) (fun y => ∏ i ∈ s, v i y) := by
  simpa only [← Finset.prod_apply] using sharp_prod h

lemma ét_sub_right (a z : ℂ) : ÉtAt (fun w => w - a) z := by
  rw [étAt_complex]
  exact ⟨analyticAt_id.sub analyticAt_const, by simp⟩

lemma Patch.sharp_sub (p : Chart X) {z : ℂ} (hz : z ∈ p.source) :
    Sharp (p z) 1 (fun y => p.symm y - z) :=
  ((ét_sub_right z _).comp (p.symm.étAt (p.map_source hz))).sharp (by simp [hz])

lemma ÉtAt.depth_travel (c : ℂ → X) {p : X → ℂ}
    (hp : ÉtAt p (c 0)) (hc : ÉtAt c 0) (h0 : p (c 0) = 0) (n : ℤ) :
    Depth (0:ℂ) (n+1) (fun z => p (c z) ^ n - z ^ n * deriv (p ∘ c) 0 ^ n) := by
  have ⟨hs,e⟩ := lead_change (starts_zpow n) (hp.comp hc) h0
  apply depth_complex.mpr
  refine (hs.sub (starts_term n (deriv (p ∘ c) 0 ^ n))).step.mpr ?_
  have h : coeff n (fun z => z ^ n) = 1 := by simpa using coeff_term n n 1
  rw [map_sub, coeff_term, e,h]
  simp

/-- Simple pole transport along a coordinate. -/
lemma pole_change (c : Chart X) {z : ℂ} (hz : z ∈ c.source) {p : X → ℂ}
    (hp : ÉtAt p (c z)) (h0 : p (c z) = 0) :
    Depth (c z) 0 (fun y => (c.symm y - z)⁻¹ - deriv (p ∘ c) z * (p y)⁻¹) := by
  obtain ⟨ha,hd⟩ := étAt_complex.mp (hp.comp (c.étAt hz))
  let s w := c (z+w)
  have h := ÉtAt.depth_travel s (p:=p) (by simpa [s]) (c.ét_shift hz) (by simpa [s]) (-1)
  have e : deriv (p ∘ s) 0 = deriv (p ∘ c) z := by
    change deriv (fun w => (p ∘ c) (z+w)) 0 = _
    rw [deriv_comp_const_add, add_zero]
  rw [e] at h
  rw [depth_shift c hz, ← depth_complex]
  refine (h.smul (-deriv (p ∘ c) z)).congr ?_
  have ht : Tendsto (z + ·) (𝓝[≠] 0) (𝓝 z) := by
    simpa using ((ét_add_left z 0).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
  filter_upwards [ht.eventually (c.source_mem_nhds hz)] with w hw
  simp [s,c.left_inv (show z+w ∈ c.source from hw)]
  field_simp
  ring

/-- Any choice of local coordinate here suffices. -/
def lead (x : X) (n : ℤ) : (X → ℂ) →ₗ[ℂ] ℂ where
  toFun f := coeff n (f ∘ germChart x)
  map_add' _ _ := (coeff n).map_add _ _
  map_smul' _ _ := (coeff n).map_smul _ _

lemma Depth.upgrade (hf : Depth x n f) (h : ∀ k ∈ Finset.Ico n m, lead x k f = 0) :
    Depth x m f := by
  have hs : Starts n (f ∘ germChart x) := by
    rwa [← depth_chart _ (germChart_src x), germChart_zero]
  simpa using (depth_chart _ (germChart_src x)).mpr (hs.upgrade h)

lemma Depth.lead_zero (hf : Depth x n f) (hm : m < n) : lead x m f = 0 := by
  have hs : Starts n (f ∘ germChart x) := by
    rwa [← depth_chart _ (germChart_src x), germChart_zero]
  exact hs.coeff_eq_zero hm

lemma Depth.sharp_of_lead (hf : Depth x n f) (hn : lead x n f ≠ 0) :
    Sharp x n f := ⟨hf, fun h => hn (h.lead_zero (by omega))⟩

lemma Sharp.lead_ne (hf : Sharp x n f) : lead x n f ≠ 0 := by
  refine fun h => hf.fails (hf.depth.upgrade ?_)
  intro k hk
  obtain ⟨_,_⟩ := Finset.mem_Ico.mp hk
  rwa [show k = n by omega]

lemma lead_congr (h : f =ᶠ[𝓝[≠] x] g) : lead x n f = lead x n g :=
  coeff_congr _ (h.comp_tendsto (by simpa using (germChart x).tendstoNE (germChart_src x)))

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.RS
