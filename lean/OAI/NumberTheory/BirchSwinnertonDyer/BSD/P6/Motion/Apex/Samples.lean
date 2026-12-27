module
public import Mathlib.Probability.ProductMeasure
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Motion.Apex.Session
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Essential
import Mathlib.MeasureTheory.Function.Floor

/-!
Borel ranks; iid sampling.
-/

@[expose] public noncomputable section

set_option maxHeartbeats 40000

/-!
Borel upper and lower bounds for scores, then Borel rank.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P6.Motion.Apex
open Filter P3.Vol MeasureTheory
open scoped ENNReal Topology

variable {P : Probe} [P.Saturated] {W X Y : Ban ℝ P}
variable {d l : ℕ} {B : Ballet W d} {K : Zone d → W.Space} {D : Set (Zone d)}
open scoped Classical

/-! ## Successive limits -/

lemma limsup_range {f : ℕ → ℝ} {a b}
    (h : ∀ᶠ n in atTop, a ≤ f n ∧ f n ≤ b) :
    a ≤ limsup f atTop ∧ limsup f atTop ≤ b := by
  obtain ⟨l,u⟩ := eventually_and.mp h
  constructor
  · refine le_limsup_of_le ⟨b,u⟩ fun x hx => ?_
    obtain ⟨_,hl,hu⟩ := (l.and hx).exists
    exact hl.trans hu
  · exact limsup_le_of_le (IsBoundedUnder.isCoboundedUnder_le ⟨a,l⟩) u

lemma limsup_step {f : Row → ℝ} {x} (h : Tendsto f season (𝓝 x)) :
    Tendsto (fun k => limsup (fun n => f (k,n)) atTop) atTop (𝓝 x) := by
  refine Metric.tendsto_nhds.mpr (fun ε he => ?_)
  filter_upwards [eventually_curry_iff.mp (h.eventually (Icc_mem_nhds
    (show x-ε/2 < x by linarith) (show x < x+ε/2 by linarith)))] with k hk
  obtain ⟨l,u⟩ := limsup_range hk
  rw [Real.dist_eq,abs_lt]
  constructor <;> linarith

private lemma measurable_season {α : Type} [MeasurableSpace α]
    (f : Row → α → ℝ) (hf : ∀ r, Measurable (f r))
    (g : α → ℝ) (h : ∀ x, Tendsto (fun r => f r x) season (𝓝 (g x))) : Measurable g := by
  let F k x := limsup (fun n => f (k,n) x) atTop
  refine measurable_of_tendsto_metrizable (f := F) ?_ (tendsto_pi_nhds.mpr ?_)
  · intro k; exact Measurable.limsup (f := fun n => f (k,n)) (fun n => hf _)
  · intro x; exact limsup_step (f := fun r => f r x) (h x)

structure Watch (D : Set (Zone d)) where
  set : Set (Zone d)
  meas : MeasurableSet set
  sub : set ⊆ D

def gate (S : Set (Zone d)) (K : Zone d → W.Space) (x : Zone d) :=
  if x ∈ S then K x else ⊥

namespace Watch
variable (s : Watch D)

def slot (n : ℕ) (A : D → Body W) (x : Zone d) : Body W :=
  if h : x ∈ s.set then A ⟨x,s.sub h⟩ else Body.tiny W n

omit [P.Saturated] in
lemma slot_size {n} {A : D → Body W} (h : ∀ x, (A x).Size n) (x) :
    (s.slot n A x).Size n := by
  unfold slot
  split
  · exact h _
  · exact Body.tiny_size _

def body (b : Book B K D) (r : Row) := s.slot r.2 (b.A r)

lemma bodies (b : Book B K D) (x) :
    ModelsBody (gate s.set K x) (fun r => s.body b r x) := by
  by_cases hx : x ∈ s.set
  · simpa [gate,hx,body,slot] using b.models ⟨x,s.sub hx⟩
  · simpa [gate,hx,body,slot] using (models_tiny (W := W))

abbrev Group (d : ℕ) := ℕ × (Fin d → ℤ)

def key (δ : ℝ) (x : Zone d) : Group d :=
  if x ∈ s.set then (1, fun i => ⌊x i / δ⌋) else (0,0)

lemma key_measurable (δ : ℝ) : Measurable (s.key δ) :=
  Measurable.ite s.meas (measurable_const.prodMk
    (_root_.Measurable.of_eval fun i =>
      ((show Measurable (fun x : Zone d => x i) from measurable_pi_apply i).div_const δ).floor)) measurable_const

omit [P.Saturated] in
lemma slot_tax {δ : ℝ} (hd : 0 < δ) (n : ℕ) {ε : ℝ} (he : 0 ≤ ε) (A : D → Body W)
    (h : ∀ x y : D, dist x y ≤ δ → (A x).tax (A y) / n ≤ ε) {x y}
    (k : s.key δ x = s.key δ y) :
    (s.slot n A x).tax (s.slot n A y) / n ≤ ε := by
  unfold slot
  split <;> rename_i hx <;> split <;> rename_i hy
  · apply h
    change dist x y ≤ δ
    simp only [key,hx,hy,_root_.ite_true,Prod.mk.injEq,true_and] at k
    refine (dist_pi_le_iff hd.le).mpr (fun i => ?_)
    have f (z : ℝ) : (⌊z/δ⌋ : ℝ) * δ ≤ z ∧ z < ((⌊z/δ⌋ : ℝ) + 1)*δ :=
      ⟨(le_div_iff₀ hd).mp (Int.floor_le _), (div_lt_iff₀ hd).mp (Int.lt_floor_add_one _)⟩
    have a := f (x i)
    rw [congrFun k i] at a
    rw [Real.dist_eq,abs_le]
    constructor <;> linarith [f (y i)]
  · simp [key,hx,hy] at k
  · simp [key,hx,hy] at k
  · simp [Body.tax,he]

end Watch

abbrev Pack (d l : ℕ) := Fin (l+1) → Zone d

/-! ## Bracket by Borel functions -/

namespace Book

variable (b : Book B K D) (s : Watch D) (c : Crop W X)

/-- Flag: take the negative, for the minus contribution. -/
def signed (neg : Bool) (x : ℝ) := if neg then -x else x

def score (r : Row) (x : Pack d l) : ℝ :=
  c.score r.2 (fun i => s.body b r (x i))

def group (r : Row) (x : Pack d l) (i : Fin (l+1)) :=
  s.key (Real.exp (-(b.fineness r.1 r.2 : ℝ))) (x i)

def band (neg : Bool) (r : Row) (x : Pack d l) : Set ℝ :=
  (signed neg ∘ b.score s c r) '' {y | b.group s r y = b.group s r x}

def ceiling (neg : Bool) (r : Row) (x : Pack d l) : ℝ :=
  sSup (b.band s c neg r x)

variable (neg : Bool)

lemma ceiling_measurable (r : Row) :
    Measurable (b.ceiling (l := l) s c neg r) := by
  have h : Measurable (b.group (l := l) s r) :=
    _root_.Measurable.of_eval (fun i => (s.key_measurable _).comp (measurable_pi_apply i))
  exact (measurable_of_countable (fun k =>
    sSup ((signed neg ∘ b.score (l := l) s c r) '' {y | b.group s r y = k}))).comp h

lemma band_mem (r : Row) (x : Pack d l) :
    signed neg (b.score s c r x) ∈ b.band s c neg r x := ⟨x,rfl,rfl⟩

variable (fw : W.Finite) (fx : X.Finite)
include fx

lemma band_bound {r : Row} {x : Pack d l} {a} (ha : a ∈ b.band s c neg r x) :
    |a| ≤ X.dim * (2*l+3) := by
  obtain ⟨y,_,rfl⟩ := ha
  have h : |b.score s c r y| ≤ _ :=
    c.score_bound fx _ (fun _ => s.slot_size (b.size_ok _) _)
  cases neg <;> simpa [Function.comp,signed]

lemma ceiling_ge (r : Row) (x : Pack d l) :
    signed neg (b.score s c r x) ≤ b.ceiling s c neg r x :=
  le_csSup ⟨_, fun _ ha => (abs_le.mp (b.band_bound s c neg fx ha)).2⟩
    (b.band_mem s c neg r x)

lemma ceiling_bound (r : Row) (x : Pack d l) :
    |b.ceiling s c neg r x| ≤ X.dim * (2*l+3) := by
  have m := b.band_mem s c neg r x
  exact abs_le.mpr ⟨(abs_le.mp (b.band_bound s c neg fx m)).1.trans (ceiling_ge _ _ _ _ fx _ _),
    csSup_le ⟨_,m⟩ (fun a ha => (abs_le.mp (b.band_bound s c neg fx ha)).2)⟩

include fw

lemma ceiling_close (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ r in season, ∀ x : Pack d l,
      b.ceiling s c neg r x ≤ signed neg (b.score s c r x) + ε := by
  let δ := ε / (l+1)
  have hd : 0 < δ := by unfold δ; positivity
  have eq : (l+1)*δ = ε := by unfold δ; field_simp
  filter_upwards [b.osc fw δ hd] with r hr
  have compare (x y : Pack d l) (k : b.group s r x = b.group s r y) :
      b.score s c r x ≤ b.score s c r y + ε := by
    rw [← eq]
    exact c.compare fx _ _ (fun i =>
      s.slot_tax (Real.exp_pos _) _ hd.le _ hr (congrFun k i))
  intro x
  refine csSup_le ⟨_,b.band_mem s c neg r x⟩ ?_
  rintro _ ⟨y,ky,rfl⟩
  change b.group s r y = _ at ky
  change signed neg (b.score s c r y) ≤ _
  unfold signed
  split <;> linarith only [compare x y ky.symm,compare y x ky]

lemma ceiling_limit (x : Pack d l) (a : ℝ)
    (t : Tendsto (fun n => c.score n
      (fun i => Body.padded (gate s.set K (x i)) n)) atTop (𝓝 a)) :
    Tendsto (fun r => b.ceiling s c neg r x) season (𝓝 (signed neg a)) := by
  have lim : Tendsto (fun r => b.score s c r x) season (𝓝 a) :=
    c.limit fx _ _ (fun _ => s.bodies b _) t
  have h : Tendsto (fun r => signed neg (b.score s c r x)) season (𝓝 (signed neg a)) := by
    cases neg
    · exact lim
    · exact lim.neg
  refine Metric.tendsto_nhds.mpr (fun ε he => ?_)
  filter_upwards [Metric.tendsto_nhds.mp h _ (half_pos he),
    b.ceiling_close (l := l) s c neg fw fx _ (half_pos he)] with r hr hc
  rw [Real.dist_eq,abs_lt] at hr ⊢
  constructor <;> linarith only [hr.1,hr.2,hc x,b.ceiling_ge s c neg fx r x]

end Book

/-! ## Borel rank -/

lemma Ballet.cover (B : Ballet W d) :
    ∃ Q : ℕ → Set (Zone d), (∀ n, Q n ⊆ B.region) ∧ (∀ n, IsCompact (Q n)) ∧
      ∀ x ∈ B.region, ∀ᶠ n in atTop, x ∈ Q n := by
  let := B.isOpen.locallyCompactSpace
  refine ⟨fun n => Subtype.val '' compactCovering B.region n, ?_,
    fun n => (isCompact_compactCovering B.region n).image continuous_subtype_val, ?_⟩
  · rintro n _ ⟨x,_,rfl⟩; exact x.property
  · intro x hx
    obtain ⟨n,hn⟩ := Set.iUnion_eq_univ_iff.mp (iUnion_compactCovering B.region) ⟨x,hx⟩
    filter_upwards [eventually_ge_atTop n] with m hm
    exact ⟨⟨x,hx⟩, compactCovering_subset _ hm hn,rfl⟩

def dimension (F : Zone d → W.Space) (x : Pack d l) := (⨆ i, F (x i)).dim

lemma Book.measurable (fw : W.Finite) (b : Book B K D) (s : Watch D) :
    Measurable (dimension (l := l) (gate s.set K)) := by
  refine measurable_season (b.ceiling s (Crop.plain W) false)
    (b.ceiling_measurable _ _ _) _ ?_
  intro x
  exact b.ceiling_limit s (Crop.plain W) false fw fw x _
    (Body.score_pad_limit (fun i => gate s.set K (x i)) fw)

lemma Valid.measurable (fw : W.Finite) (v : Valid B K)
    (S : Set (Zone d)) (m : MeasurableSet S) (h : S ⊆ B.region) :
    Measurable (dimension (l := l) (gate S K)) := by
  obtain ⟨Q,q,c,e⟩ := B.cover
  refine measurable_of_tendsto_metrizable
    (f := fun n => dimension (gate (S ∩ Q n) K))
    ?_ (tendsto_pi_nhds.mpr ?_)
  · intro n
    obtain ⟨b⟩ := v.book fw (q n) (c n)
    exact b.measurable fw ⟨_, m.inter (c n).measurableSet, Set.inter_subset_right⟩
  · intro x
    have slot (i) : ∀ᶠ n in atTop, gate (S ∩ Q n) K (x i) = gate S K (x i) := by
      by_cases hx : x i ∈ S
      · filter_upwards [e (x i) (h hx)] with n hn
        simp [gate,hx,hn]
      · simp [gate,hx]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_all.mpr slot] with n hn
    exact congrArg Ban.Space.dim (iSup_congr (fun i => (hn i).symm))

end BSD.P6.Motion.Apex

/-!
Almost-sure sampling of the essential join.
-/

namespace BSD.P6.Motion.Apex
open Filter P3.Vol MeasureTheory
open scoped ENNReal Topology

variable {P : Probe} [P.Saturated] {W X Y : Ban ℝ P}
variable {d l : ℕ} {B : Ballet W d} {K : Zone d → W.Space} {D : Set (Zone d)}

abbrev Draw (d : ℕ) := ℕ → Zone d
abbrev iid (μ : Measure (Zone d)) : Measure (Draw d) :=
  Measure.infinitePi (fun _ => μ)

private def insertOne (p : Draw d × Zone d) : Draw d
| 0 => p.2
| n+1 => p.1 n

variable (μ : Measure (Zone d)) [IsProbabilityMeasure μ]

private lemma insert_law :
    MeasurePreserving insertOne ((iid μ).prod μ) (iid μ) := by
  have m : Measurable (insertOne (d := d)) := by
    refine _root_.Measurable.of_eval ?_
    rintro (_|n)
    · exact measurable_snd
    · exact (measurable_pi_apply n).comp measurable_fst
  refine ⟨m, Measure.eq_infinitePi _ fun s t ht => ?_⟩
  let u := s.preimage Nat.succ (Nat.succ_injective.injOn)
  have e : u.image Nat.succ = s.erase 0 := by
    ext n
    cases n <;> simp [u]
  have prod : (∏ i ∈ u, μ (t (i+1))) = ∏ i ∈ s.erase 0, μ (t i) := by
    rw [← e, Finset.prod_image Nat.succ_injective.injOn]
  rw [Measure.map_apply m (.pi s.countable_toSet (fun _ _ => ht _))]
  have pre : insertOne ⁻¹' Set.pi s t =
      Set.pi u (fun i => t (i+1)) ×ˢ (if 0 ∈ s then t 0 else Set.univ) := by
    ext ⟨x,y⟩
    simp only [Set.mem_preimage, Set.mem_pi, Finset.mem_coe,
      Set.mem_prod, u, Finset.mem_preimage]
    constructor
    · intro h
      refine ⟨fun _ hi => h _ hi, ?_⟩
      split
      · exact h 0 ‹_›
      · trivial
    · rintro ⟨h,h₀⟩ (_|n) hi
      · rw [_root_.ite_eq_left hi] at h₀; exact h₀
      · exact h n hi
  rw [pre,Measure.prod_prod,iid,Measure.infinitePi_pi _ (fun _ _ => ht _),prod]
  split
  · exact Finset.prod_erase_mul _ _ ‹_›
  · rw [measure_univ,mul_one,Finset.erase_eq_of_notMem ‹_›]

def take (l : ℕ) (x : Draw d) : Pack d l := fun i => x i.val

lemma measurable_take (l : ℕ) : Measurable (take (d := d) l) :=
  _root_.Measurable.of_eval fun i => measurable_pi_apply i.val

def sampled (F : Zone d → W.Space) (x : Draw d) := ⨆ i, F (x i)

lemma dimension_bound (fw : W.Finite) (F : Zone d → W.Space) (x : Pack d l) :
    |dimension F x| ≤ W.dim := by
  rw [dimension, abs_of_nonneg (dn _)]
  exact Ban.Space.dim_le _ fw

lemma rank_limit (fw : W.Finite) (F : Zone d → W.Space) (x : Draw d) :
    Tendsto (fun l => dimension F (take l x)) atTop (𝓝 (sampled F x).dim) := by
  let K l := ⨆ i : Fin (l+1), F (x i)
  have mono : Monotone K := by
    intro l n h
    refine iSup_le fun i => ?_
    let j : Fin (n+1) := ⟨i.val, lt_of_lt_of_le i.isLt (Nat.add_le_add_right h _)⟩
    exact le_iSup (fun i : Fin (n+1) => F (x i)) j
  have eq : sampled F x = ⨆ l, K l := by
    apply le_antisymm
    · refine iSup_le (fun i => le_trans ?_ (le_iSup K i))
      exact le_iSup (fun j : Fin (i+1) => F (x j)) (Fin.last i)
    · exact iSup_le fun _ => iSup_le fun i => le_iSup (fun j => F (x j)) _
  have t : Tendsto (fun l => (K l).rank) atTop (𝓝 (sampled F x).rank) := by
    rw [eq,Ban.Space.rank_iSup _ mono.directed_le]
    exact tendsto_atTop_iSup (fun _ _ h => Ban.Space.rank_mono (mono h))
  change Tendsto (fun l => (K l).dim) _ _
  simp_rw [← Ban.Space.toReal_rank]
  exact (ENNReal.tendsto_toReal
    (Ban.finite_iff.mp ((sampled F x).finite fw))).comp t

lemma bounded_integrable {α : Type} [MeasurableSpace α] (ν : Measure α) [IsFiniteMeasure ν]
    {f : α → ℝ} (hf : Measurable f) {M : ℝ} (h : ∀ x, |f x| ≤ M) : Integrable f ν :=
  Integrable.of_bound hf.aestronglyMeasurable M
    (.of_forall fun x => by rw [Real.norm_eq_abs]; exact h x)

private lemma stationarity {α β : Type} [MeasurableSpace α] [MeasurableSpace β]
    {ν : Measure α} [IsFiniteMeasure ν] {ρ : Measure β}
    {f g : α → β} (hf : MeasurePreserving f ν ρ) (hg : MeasurePreserving g ν ρ)
    {r : β → ℝ} (m : Measurable r) {M} (b : ∀ y, |r y| ≤ M)
    (le : ∀ x, r (f x) ≤ r (g x)) : ∀ᵐ x ∂ν, r (g x) = r (f x) := by
  have i : Integrable (fun x => r (f x)) ν :=
    bounded_integrable ν (m.comp hf.measurable) (fun _ => b _)
  have j : Integrable (fun x => r (g x)) ν :=
    bounded_integrable ν (m.comp hg.measurable) (fun _ => b _)
  have e : ∫ x, r (g x) - r (f x) ∂ν = 0 := by
    rw [integral_sub j i,
        ← integral_map hf.measurable.aemeasurable m.aestronglyMeasurable,
        ← integral_map hg.measurable.aemeasurable m.aestronglyMeasurable,
        hf.map_eq,hg.map_eq,sub_self]
  exact ((integral_eq_zero_iff_of_nonneg
    (fun x => sub_nonneg.mpr (le x)) (j.sub i)).mp e).mono fun _ => sub_eq_zero.mp

open Ban

lemma drawn_le (fw : W.Finite) (F : Zone d → W.Space) :
    ∀ᵐ x ∂iid μ, ∀ i, F (x i) ≤ essentialSup (ae μ) F := by
  refine ae_all_iff.mpr (fun i => ?_)
  have mp : MeasurePreserving (fun x : Draw d => x i) (iid μ) μ :=
    measurePreserving_eval_infinitePi (fun _ => μ) i
  exact mp.quasiMeasurePreserving.ae (p := fun y => F y ≤ essentialSup (ae μ) F)
      (eventually_le_essentialSup (Space.dim_strictMono fw))

private lemma exhaust (fw : W.Finite) (F : Zone d → W.Space)
    (m : ∀ l, Measurable (dimension (l := l) F)) :
    ∀ᵐ x ∂iid μ, sampled F x = essentialSup (ae μ) F := by
  have h : Measurable (fun x => (sampled F x).dim) :=
    measurable_of_tendsto_metrizable (fun l => (m l).comp (measurable_take l))
      (tendsto_pi_nhds.mpr fun x => rank_limit fw F x)
  have b (x) : |(sampled F x).dim| ≤ W.dim := by
    rw [abs_of_nonneg (dn _)]
    exact Space.dim_le _ fw
  have le (x) : sampled F x.1 ≤ sampled F (insertOne x) :=
    iSup_le fun i => le_iSup (fun j => F (insertOne x j)) (i+1)
  have r := Space.dim_strictMono fw
  have equal := stationarity measurePreserving_fst (insert_law μ) h b
    (fun x => r.monotone (le x))
  filter_upwards [drawn_le μ fw F, Measure.ae_ae_of_ae_prod equal] with x hx hr
  refine le_antisymm (iSup_le hx) (essentialSup_le ?_)
  filter_upwards [hr] with y e
  have eq : sampled F x = sampled F (insertOne (x,y)) := by
    rcases (le (x,y)).eq_or_lt with h | h
    · exact h
    · exact (not_lt_of_ge e.le (r h)).elim
  rw [eq]
  exact le_iSup (fun i => F (insertOne (x,y) i)) 0

theorem Valid.sampling (fw : W.Finite) (v : Valid B K)
    (S : Set (Zone d)) (m : MeasurableSet S) (h : S ⊆ B.region) :
    ∀ᵐ x ∂iid μ, sampled (gate S K) x = essentialSup (ae μ) (gate S K) :=
  exhaust μ fw _ (fun _ => v.measurable fw S m h)

lemma take_bound (fw : W.Finite) (F : Zone d → W.Space) (l) (x : Draw d) :
    |dimension F (take l x)| ≤ W.dim := dimension_bound fw ..

lemma Valid.expected_dim (fw : W.Finite) (v : Valid B K)
    (S : Set (Zone d)) (m : MeasurableSet S) (h : S ⊆ B.region) :
    Tendsto (fun l => ∫ x, dimension (gate S K) (take l x) ∂iid μ) atTop
      (𝓝 (essentialSup (ae μ) (gate S K)).dim) := by
  let r := (essentialSup (ae μ) (gate S K)).dim
  have e : ∫ _x, r ∂iid μ = r := by simp
  rw [show (essentialSup (ae μ) (gate S K)).dim = _ from e.symm]
  refine tendsto_integral_of_dominated_convergence (fun _ => W.dim)
    (fun _ => ((v.measurable fw S m h).comp (measurable_take _)).aestronglyMeasurable)
    (integrable_const _) (fun l => .of_forall fun x => take_bound fw ..) ?_
  filter_upwards [v.sampling μ fw S m h] with x hx
  dsimp only [r]
  rw [← hx]
  exact rank_limit fw ..

/-! ## Reverse Fatou along the rows -/

lemma reverse_fatou {α : Type} [MeasurableSpace α] (ν : Measure α) [IsProbabilityMeasure ν]
    {f : Row → α → ℝ} (m : ∀ r, Measurable (f r)) {M}
    (b : ∀ r x, |f r x| ≤ M) (g : α → ℝ)
    (t : ∀ᵐ x ∂ν, Tendsto (fun r => f r x) season (𝓝 (g x)))
    {c : ℝ} (hc : (∫ x, g x ∂ν) < c) :
    ∀ᶠ r in season, (∫ x, f r x ∂ν) < c := by
  let u k x := limsup (fun n => f (k,n) x) atTop
  have um k : Measurable (u k) :=
    Measurable.limsup (f := fun n => f (k,n)) (fun n => m (k,n))
  have ub k x : |u k x| ≤ M :=
    abs_le.mpr (limsup_range (f := fun n => f (k,n) x) (.of_forall fun n => abs_le.mp (b (k,n) x)))
  have tu : Tendsto (fun k => ∫ x, u k x ∂ν) atTop (𝓝 (∫ x, g x ∂ν)) :=
    tendsto_integral_of_dominated_convergence (fun _ => M)
      (fun k => (um k).aestronglyMeasurable) (integrable_const _)
      (fun k => .of_forall (fun x => ub k x))
      (t.mono (fun x hx => limsup_step (f := fun r => f r x) hx))
  rw [eventually_curry_iff]
  filter_upwards [tu.eventually (gt_mem_nhds hc)] with k hk
  let v n x := max (f (k,n) x) (u k x)
  have vm n : Measurable (v n) := (m (k,n)).max (um k)
  have vb n x : |v n x| ≤ M := by
    rcases max_choice (f (k,n) x) (u k x) with h | h
    · simpa [v,h] using b (k,n) x
    · simpa [v,h] using ub k x
  have tv (x) : Tendsto (fun n => v n x) atTop (𝓝 (u k x)) := by
    refine tendsto_order.mpr ⟨fun a ha => .of_forall (fun _ => ha.trans_le (le_max_right ..)),
      fun a ha => ?_⟩
    have := eventually_lt_of_limsup_lt ha
      (isBoundedUnder_of_eventually_le (.of_forall fun n => (abs_le.mp (b (k,n) x)).2))
    exact this.mono (fun _ hn => max_lt hn ha)
  have i : Tendsto (fun n => ∫ x, v n x ∂ν) atTop (𝓝 (∫ x, u k x ∂ν)) :=
    tendsto_integral_of_dominated_convergence (fun _ => M)
      (fun n => (vm n).aestronglyMeasurable) (integrable_const _)
      (fun n => .of_forall fun x => vb n x) (.of_forall tv)
  filter_upwards [i.eventually (gt_mem_nhds hk)] with n hn
  exact (integral_mono (bounded_integrable ν (m (k,n)) (b (k,n)))
    (bounded_integrable ν (vm n) (vb n))
    (fun _ => le_max_left ..)).trans_lt hn

end BSD.P6.Motion.Apex

end OAI.NumberTheory.BirchSwinnertonDyer
