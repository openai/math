module

import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Restrict.Moment
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Cascade.Cascade
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Primary.ChartData

@[expose] public noncomputable section

/-!
# Moving through the cube

Iterate the step inequality. Averaging becomes a cube volume.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Restrict.Move

open Real MeasureTheory SharedCat P2 Primary

namespace Box

variable {ι : Type} [Fintype ι]

def uniform : Measure ℝ := volume.restrict (.Icc 0 1)

instance : IsProbabilityMeasure uniform := by
  constructor; simp [uniform]

open Set Function

def law : Measure (ι → ℝ) := Measure.pi (fun _ => uniform)

instance : IsProbabilityMeasure (law (ι := ι)) := by unfold law; infer_instance

lemma refresh [DecidableEq ι] (i : ι) :
    MeasurePreserving (fun p => update p.2 i p.1) (uniform.prod law) law := by
  exact (Moments.refresh uniform i).comp Measure.measurePreserving_swap

variable (S : Finset ι) (d : ι → ℝ)

def region (t : ℝ) : Set (ι → ℝ) := {y | t + ∑ i ∈ S, d i * y i < 1}

omit [Fintype ι] in
lemma measurable_region (t) : MeasurableSet (region S d t) :=
  measurableSet_lt (by fun_prop) measurable_const

def vol (t : ℝ) : ℝ := law.real (region S d t)

lemma anti : Antitone (vol S d) :=
  fun _ _ h => measureReal_mono (fun _ hy => lt_of_le_of_lt (add_le_add h le_rfl) hy)

lemma nonneg (t) : 0 ≤ vol S d t := measureReal_nonneg
lemma le_one (t) : vol S d t ≤ 1 := measureReal_le_one

lemma zero {t} (h : 1 ≤ t) : vol ∅ d t = 0 := by
  simp [vol, region, not_lt.mpr h]

lemma congr {e : ι → ℝ} (he : ∀ i ∈ S, d i = e i) : vol S d = vol S e := by
  funext t
  have eq (y : ι → ℝ) : ∑ i ∈ S, d i * y i = ∑ i ∈ S, e i * y i :=
    Finset.sum_congr rfl fun i hi => by rw [he i hi]
  simp [vol, region, eq]

lemma slice [DecidableEq ι] {i} (hi : i ∈ S) (t) :
    vol S d t = ∫ x in (0:ℝ)..1, vol (S.erase i) d (t + d i*x) := by
  have h := measurable_region S d t
  have hp := h.preimage (refresh i).measurable
  rw [vol, Measure.real, ← (refresh i).measure_preimage h.nullMeasurableSet,
    Measure.prod_apply hp, ← integral_toReal (measurable_measure_prodMk_left hp).aemeasurable
      (.of_forall fun _ => measure_lt_top ..)]
  have eq (x : ℝ) : Prod.mk x ⁻¹' ((fun p => update p.2 i p.1) ⁻¹' region S d t)
      = region (S.erase i) d (t + d i*x) := by
    ext y
    simp only [mem_preimage,region,_root_.Set.mem_ofPred]
    rw [← Finset.add_sum_erase _ _ hi, update_self, ← add_assoc,
      Finset.sum_congr rfl (fun j hj => by rw [update_of_ne (Finset.mem_erase.mp hj).1])]
  simp_rw [eq]
  rw [uniform, integral_Icc_eq_integral_Ioc, intervalIntegral.integral_of_le zero_le_one]
  rfl

lemma law_eq : law (ι := ι) = volume.restrict (Icc 0 1) := by
  rw [← pi_univ_Icc]
  exact (Measure.restrict_pi_pi (fun _ => volume) _).symm

lemma simplex {d : WithBot ι → ℝ} (h : d ⊥ = 1) (t) :
    vol Finset.univ d t = simplexVol (fun i : ι => d i) t := by
  rw [vol, law_eq, Measure.real, Measure.restrict_apply (measurable_region ..),
    simplexVol, Measure.real]
  refine congrArg (fun s => (volume s).toReal) ?_
  ext y
  have h' : ∑ i, d i * y i = d ⊥ * y ⊥ + ∑ i : ι, d i * y i :=
    Fintype.sum_option (fun i => d i * y i)
  simp only [mem_inter_iff,region,_root_.Set.mem_ofPred,simplexValue,h',h,one_mul,Cube]
  rw [and_comm, sub_sub, lt_sub_iff_add_lt]

lemma simplex_le {d : WithBot ι → ℝ} (h : 1 ≤ d ⊥) (t) :
    simplexVol (fun i : ι => d i) t / d ⊥ ≤ vol Finset.univ d t := by
  classical
  let e : WithBot ι → ℝ := WithBot.recBotCoe 1 (fun i => d i)
  have he : e ⊥ = 1 := rfl
  let S : Finset (WithBot ι) := Finset.univ.erase ⊥
  have he' : vol S e = vol S d := by
    apply congr
    intro i hi
    induction i using WithBot.recBotCoe
    · exact ((Finset.mem_erase.mp hi).1 rfl).elim
    · rfl
  change simplexVol (fun i : ι => e i) t / _ ≤ _
  rw [← simplex he, div_le_iff₀' (zero_lt_one.trans_le h),
    slice _ e (Finset.mem_univ ⊥), slice _ d (Finset.mem_univ ⊥), he']
  simp_rw [he,one_mul]
  rw [← smul_eq_mul, intervalIntegral.smul_integral_comp_mul_left
    (fun x => vol S d (t + x)), mul_zero, mul_one]
  exact intervalIntegral.integral_mono_interval le_rfl zero_le_one h
    (.of_forall fun _ => nonneg ..)
    ((anti S d).comp_monotone (fun _ _ h => add_le_add le_rfl h)).intervalIntegrable

end Box

namespace Box

open Set Filter Topology

variable {ι : Type} [Fintype ι]
variable (S : Finset ι) (d : ι → ℝ)

lemma vol_limit (t) : Tendsto (fun s : Ioi t => vol S d s) atBot (𝓝 (vol S d t)) := by
  have a : Antitone (region S d) :=
    fun _ _ h _ hy => lt_of_le_of_lt (add_le_add h le_rfl) hy
  have lim := tendsto_measure_iUnion_atBot (μ := law)
    (a.comp_monotone (Subtype.mono_coe (p := (· ∈ Ioi t))))
  have e : (⋃ s : Ioi t, region S d s) = region S d t := by
    apply le_antisymm (iUnion_subset fun s => a (le_of_lt s.2))
    intro y hy
    change t + ∑ i ∈ S, d i * y i < 1 at hy
    obtain ⟨s,h,k⟩ := exists_between (lt_sub_iff_add_lt.mpr hy)
    exact mem_iUnion.mpr ⟨⟨s,h⟩,lt_sub_iff_add_lt.mp k⟩
  simp only [Function.comp_def,e] at lim
  exact (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp lim

end Box
open Cascade

/-- Normalized mass and directed gaps pointwise in threshold z.
The gap at t is from the z join to the test level at t. -/
structure Profile where
  m : ℝ → ℝ
  gap : ℝ → ℝ → ℝ

namespace Profile

structure Sound (p : Profile) : Prop where
  mass : Antitone p.m
  anti (t) : Antitone (p.gap t)
  nn (t z) : 0 ≤ p.gap t z
  le (t z) : p.gap t z ≤ p.m z
  mono {t u} : t ≤ u → ∀ z, p.gap t z ≤ p.gap u z
  hit (t) : Antitone (fun z => p.m z - p.gap t z)

lemma Sound.nonneg {p : Profile} (hp : Sound p) (z) : 0 ≤ p.m z :=
  (hp.nn 0 z).trans (hp.le 0 z)

structure Last (p : Profile) (e w : ℝ) : Prop extends Sound p where
  upper (z) : |z| ≤ w → p.m z ≤ (1+e) * decay z
  terminal (z) : |z| ≤ w → ∀ t, t+e ≤ 1 → p.gap t z ≤ e

structure Test (e w z h : ℝ) (n : ℕ) : Prop where
  window : |z| ≤ w
  lo : e ≤ h
  hi : h ≤ w
  count : (n:ℝ) ≤ w

/-- Estimates between profiles at a move of slope d. -/
structure Step (p q : Profile) (e w d : ℝ) : Prop extends Sound p where
  pos : 0 < d
  rank (z h n) : Test e w z h n →
    (1-5*e) * right z h n p.m ≤ q.m z + e
  test (z h n) : Test e w z h n → ∀ t,
    (1-5*e) * right z h n (p.gap t) ≤
      (∫ y in (0:ℝ)..1, q.gap (t + d*y + e) z) + e

variable {ι : Type} [LinearOrder ι]

def Upper (S : Finset ι) : Prop := ∀ i ∈ S, ∀ j, i ≤ j → j ∈ S

structure Run (e w : ℝ) (d : ι → ℝ) (x : Finset ι → Profile) : Prop where
  last : Last (x ∅) e w
  step {S : Finset ι} {i} : Upper S → i ∈ S → (∀ j ∈ S, i ≤ j) →
    Step (x S) (x (S.erase i)) e w (d i)

/-! ## Ultralimits: matching and recovery -/

open Filter Topology

variable {α : Type} {v : Ultrafilter α} {p q : α → Profile}
variable {e w : α → ℝ}

structure RangeOK (v : Ultrafilter α) (e w : α → ℝ) : Prop where
  small : Tendsto e v (𝓝 0)
  large : Tendsto w v atTop

lemma RangeOK.discount (r : RangeOK v e w) :
    Tendsto (fun i => 1-5*e i) v (𝓝 1) := by
  simpa using (r.small.const_mul 5).const_sub 1

lemma RangeOK.test (r : RangeOK v e w) (z) {h} (hh : 0 < h) (n) :
    ∀ᶠ i in v, Test (e i) (w i) z h n := by
  filter_upwards [r.large.eventually (eventually_ge_atTop |z|),
    r.small.eventually (ge_mem_nhds hh), r.large.eventually (eventually_ge_atTop h),
    r.large.eventually (eventually_ge_atTop (n:ℝ))] using fun _ a b c d => ⟨a,b,c,d⟩

def limit (v : Ultrafilter α) (p : α → Profile) : Profile where
  m z := limUnder v (fun i => (p i).m z)
  gap t z := limUnder v (fun i => (p i).gap t z)

structure Safe (v : Ultrafilter α) (p : α → Profile) : Prop where
  valid : ∀ᶠ i in v, (p i).Sound
  mass (z) : Tendsto (fun i => (p i).m z) v (𝓝 ((limit v p).m z))
  fade : Fade (limit v p).m

namespace Safe
private lemma squeezed {f g : α → ℝ} {x : ℝ}
    (hg : Tendsto g v (𝓝 x)) (hf : ∀ᶠ i in v, f i ∈ Set.Icc 0 (g i)) :
    Tendsto f v (𝓝 (limUnder v f)) := by
  have h : ∀ᶠ i in v, f i ∈ Set.Icc 0 (x+1) := by
    filter_upwards [hf,hg.eventually (ge_mem_nhds (lt_add_one x))]
      using fun _ h k => ⟨h.1,h.2.trans k⟩
  obtain ⟨y,_,hy⟩ := isCompact_Icc.ultrafilter_le_nhds (v.map f) (le_principal_iff.mpr h)
  exact tendsto_nhds_limUnder ⟨y,hy⟩

private lemma make (hp : ∀ᶠ i in v, (p i).Sound) (c : ℝ)
    (bound : ∀ z, ∃ f x, Tendsto f v (𝓝 x) ∧ x ≤ c * decay z ∧ ∀ᶠ i in v, (p i).m z ≤ f i) :
    Safe v p := by
  have m (z) : Tendsto (fun i => (p i).m z) v (𝓝 ((limit v p).m z)) := by
    obtain ⟨_,_,h,_,b⟩ := bound z
    exact squeezed h ((hp.and b).mono fun _ k => ⟨k.1.nonneg _,k.2⟩)
  refine ⟨hp,m,(fun z => ge_of_tendsto (m z) (hp.mono fun _ h => h.nonneg z)),
    (fun _ _ k => le_of_tendsto_of_tendsto (m _) (m _) ?_),c,?_⟩
  · exact hp.mono fun _ h => h.mass k
  · intro z
    obtain ⟨_,_,h,d,b⟩ := bound z
    exact (le_of_tendsto_of_tendsto (m z) h b).trans d

lemma gap (hp : Safe v p) (t z) :
    Tendsto (fun i => (p i).gap t z) v (𝓝 ((limit v p).gap t z)) :=
  squeezed (hp.mass z) (hp.valid.mono fun _ h => ⟨h.nn _ _,h.le _ _⟩)

lemma gap_le (hp : Safe v p) (t z) : (limit v p).gap t z ≤ (limit v p).m z :=
  le_of_tendsto_of_tendsto (hp.gap ..) (hp.mass _) (hp.valid.mono fun _ h => h.le _ _)

lemma fade_gap (hp : Safe v p) (t) : Fade ((limit v p).gap t) :=
  let ⟨c,hc⟩ := hp.fade.bound
  ⟨fun _ => ge_of_tendsto (hp.gap ..) (hp.valid.mono fun _ h => h.nn _ _),
    fun _ _ k => le_of_tendsto_of_tendsto (hp.gap ..) (hp.gap ..)
      (hp.valid.mono fun _ h => h.anti _ k), c, fun z => (hp.gap_le t z).trans (hc z)⟩

variable (r : RangeOK v e w) {d : ℝ} (s : ∀ᶠ i in v, Step (p i) (q i) (e i) (w i) d)
include r s

/-- Avoid extended limits by first propagating finiteness.
The one-term sum suffices. -/
lemma previous (hq : Safe v q) : Safe v p := by
  obtain ⟨c,hc⟩ := hq.fade.bound
  refine make (s.mono fun _ h => h.toSound) (c * exp 1) fun z =>
    ⟨_,_, ((hq.mass (z-1)).add r.small).div r.discount one_ne_zero, ?_,?_⟩
  · rw [add_zero, div_one, mul_assoc]
    simpa [decay, sub_eq_neg_add, exp_add, mul_comm] using hc (z-1)
  · filter_upwards [s,r.discount.eventually (lt_mem_nhds zero_lt_one),
      r.test (z-1) zero_lt_one 1] with i hi he k
    rw [Pi.div_apply, le_div_iff₀' he]
    simpa [right] using hi.rank _ _ _ k

lemma mass_move (hp : Safe v p) (hq : Safe v q) (z) :
    B (limit v p).m z ≤ (limit v q).m z := by
  apply B_le_of_right hp.fade
  intro h hh n
  simpa using le_of_tendsto_of_tendsto
    (r.discount.mul (right_tendsto hp.mass z h n)) ((hq.mass z).add r.small)
    ((s.and (r.test z hh n)).mono fun _ k => k.1.rank _ _ _ k.2)

lemma gap_move (hp : Safe v p) (hq : Safe v q) {t u} (htu : t < u)
    {a : ℝ} (ha : 0 < a) {k : ℕ} (hk : a*k = 1-0) (z) :
    B ((limit v p).gap t) z ≤ right 0 a k (fun y => (limit v q).gap (u+d*y) z) := by
  apply B_le_of_right (hp.fade_gap t)
  intro h hh n
  have lo := r.discount.mul (right_tendsto (hp.gap t) z h n)
  have hi := (right_tendsto (fun y => hq.gap (u+d*y) z) 0 a k).add r.small
  rw [one_mul] at lo
  rw [add_zero] at hi
  apply le_of_tendsto_of_tendsto lo hi
  filter_upwards [s,r.test z hh n,hq.valid,r.small.eventually (ge_mem_nhds (sub_pos.mpr htu))]
    with i hi k' hq' he
  apply (hi.test _ _ _ k' t).trans
  apply add_le_add _ le_rfl
  refine (right_upper ?_ ha.le hk).trans (right_le _ ha.le k ?_)
  · intro x y hxy; apply hq'.mono
    gcongr; exact hi.pos.le
  · intro y; apply hq'.mono
    linear_combination he

end Safe

variable [Fintype ι]

structure Sharp (d : ι → ℝ) (S : Finset ι) (x : Profile) : Prop where
  match_rank : x.m = decay
  cube (t z) : iter S.card (x.gap t) z + decay z * Box.vol S d t ≤ decay z

structure Matched (v : Ultrafilter α) (d : ι → ℝ) (S : Finset ι)
    (p : α → Profile) : Prop extends Safe v p, Sharp d S (limit v p)

variable {d : ι → ℝ} (r : RangeOK v e w)
include r

omit [LinearOrder ι] in
private lemma last (l : ∀ᶠ i in v, Last (p i) (e i) (w i)) :
    Safe v p ∧ (decay ≤ (limit v p).m → Sharp d ∅ (limit v p)) := by
  have hz (z : ℝ) := l.and (r.large.eventually (eventually_ge_atTop |z|))
  have hi (z : ℝ) := (r.small.const_add 1).mul_const (decay z)
  have bound (z) := (hz z).mono fun _ h => h.1.upper _ h.2
  have hp := Safe.make (l.mono fun _ h => h.toSound) _ (fun z => ⟨_,_,hi z,le_rfl,bound z⟩)
  have m (z) : (limit v p).m z ≤ decay z := by
    simpa using le_of_tendsto_of_tendsto (hp.mass z) (hi z) (bound z)
  refine ⟨hp, fun h => ⟨le_antisymm m h,fun t z => ?_⟩⟩
  change (limit v p).gap t z + _ ≤ _
  rcases lt_or_ge t 1 with ht|ht
  · have g : (limit v p).gap t z ≤ 0 := by
      apply le_of_tendsto_of_tendsto (hp.gap ..) r.small
      filter_upwards [hz z,r.small.eventually (ge_mem_nhds (sub_pos.mpr ht))]
        using fun _ h k => h.1.terminal z h.2 t (by linear_combination k)
    exact (add_le_of_nonpos_left g).trans
      (mul_le_of_le_one_right (decay_nn _) (Box.le_one ..))
  · rw [Box.zero _ ht,mul_zero,add_zero]
    exact (hp.gap_le ..).trans (m z)

private lemma step {S : Finset ι} {j} (hj : j ∈ S)
    (s : ∀ᶠ i in v, Step (p i) (q i) (e i) (w i) (d j))
    (hp : Safe v p) (hq : Safe v q) (sharp : Sharp d (S.erase j) (limit v q)) (t z) :
    iter S.card ((limit v p).gap t) z + decay z * Box.vol S d t ≤ decay z := by
  have dj := s.exists.choose_spec.pos
  rw [← le_sub_iff_add_le']
  apply le_of_tendsto ((Box.vol_limit S d t).const_mul (decay z))
  filter_upwards with u
  rw [Box.slice S d hj, ← intervalIntegral.integral_const_mul]
  apply integral_le_of_right _ zero_lt_one
  · intro a ha k hk
    let n := (S.erase j).card
    have f (y : ℝ) := hq.fade_gap (u + d j*y)
    have h1 := iter_le n (fade_B (hp.fade_gap t)) (fade_right 0 ha.le k f)
      (hp.gap_move r s hq u.2 ha hk) z
    rw [iter_right n 0 ha.le k f] at h1
    rw [← Finset.card_erase_add_one hj, iter_succ, le_sub_iff_add_le']
    apply (add_le_add h1 le_rfl).trans
    rw [← right_add]
    apply (right_le 0 ha.le k (fun _ => sharp.cube ..)).trans
    simp [right_const,hk]
  · exact fun _ _ k => mul_le_mul_of_nonneg_left (Box.anti _ _ (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left k dj.le))) (decay_nn _)

open Finset

private lemma running {x : Finset ι → α → Profile}
    (run : ∀ᶠ i in v, Run (e i) (w i) d (x · i))
    {S} (up : Upper S) :
    Safe v (x S) ∧ (decay ≤ (limit v (x S)).m →
      ∀ I ⊆ S, Upper I → Matched v d I (x I)) := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with rfl|hne
    · obtain ⟨hp,ih'⟩ := last (d := d) r (run.mono fun _ h => h.last)
      refine ⟨hp,fun h I inc _ => ?_⟩
      rw [subset_empty.mp inc]; exact ⟨hp,ih' h⟩
    let j := S.min' hne
    have hj : j ∈ S := S.min'_mem _
    have uk : Upper (S.erase j) := by
      intro a ha b l
      obtain ⟨ne,ha⟩ := mem_erase.mp ha
      exact mem_erase.mpr ⟨(lt_of_lt_of_le (lt_of_le_of_ne (S.min'_le a ha) ne.symm) l).ne',
        up a ha b l⟩
    obtain ⟨hq,next⟩ := ih _ (erase_ssubset hj) uk
    have s := run.mono fun _ h => h.step up hj (S.min'_le)
    have hp := hq.previous r s
    refine ⟨hp,fun h => ?_⟩
    have m := hp.mass_move r s hq
    have lo := B_le fade_decay hp.fade h
    rw [B_decay] at lo
    specialize next (fun z => (lo z).trans (m z))
    intro I inc upper
    by_cases ji : j ∈ I
    · have : I = S := Subset.antisymm inc fun a ha => upper j ji a (S.min'_le a ha)
      rw [this]
      have sharp := (next _ Subset.rfl uk).toSharp
      rw [sharp.match_rank] at m
      have eq := of_B_eq hp.fade fade_decay (by unfold decay; fun_prop)
        (B_decay.trans (le_antisymm lo m)).symm
      exact ⟨hp,eq,step r hj s hp hq sharp⟩
    · exact next I (fun a ha => mem_erase.mpr ⟨fun e => ji (e ▸ ha),inc ha⟩) upper

/-- The lower mass bound persists forward. Propagating
any strict excess to terminal mass would contradict the final
upper bound. This matches masses throughout, and iterating the
moves through unit cubes also controls the gaps. -/
theorem matching {x : Finset ι → α → Profile}
    (run : ∀ᶠ i in v, Run (e i) (w i) d (x · i))
    (lower : ∀ z, ∀ c < decay z, ∀ᶠ i in v, c ≤ (x univ i).m z)
    {S} (up : Upper S) :
    Matched v d S (x S) :=
  let ⟨hp,sharp⟩ := running r run (S := univ) (fun _ _ _ _ => mem_univ _)
  sharp (fun z => le_of_forall_lt_imp_le_of_dense
    (fun _ h => ge_of_tendsto (hp.mass z) (lower z _ h))) S (subset_univ _) up

omit r

namespace Matched
variable {S : Finset ι}
omit [LinearOrder ι]

lemma rank (hp : Matched v d S p) (z) : Tendsto (fun i => (p i).m z) v (𝓝 (decay z)) := by
  rw [← hp.match_rank]
  exact hp.mass z

end Matched

def budget (p : Profile) (W a z : ℝ) := ∫ t in a..1, W * (p.m z - p.gap t z)

lemma Sound.hit_anti {x : Profile} (h : x.Sound) {W : ℝ} (hW : 0 ≤ W) (z) :
    Antitone (fun t => W * (x.m z - x.gap t z)) :=
  fun _ _ k => mul_le_mul_of_nonneg_left (sub_le_sub_left (h.mono k z) _) hW

omit [LinearOrder ι] in
lemma Matched.coverage {S} (hp : Matched v d S p)
    {W a : ℝ} (hW : 0 ≤ W) (ha : a < 1) {c : ℝ → ℝ}
    (hc : ∀ z, Tendsto (fun i => (p i).budget W a z) v (𝓝 (c z))) :
    Fade c ∧ ∀ z,
      (∫ t in a..1, W * (decay z * Box.vol S d t)) ≤ iter S.card c z := by
  have fd : Fade c := by
    refine ⟨fun z => ge_of_tendsto (hc z) ?_, fun x y k =>
      le_of_tendsto_of_tendsto (hc y) (hc x) ?_, (1-a)*W, fun z => ?_⟩
    · filter_upwards [hp.valid] with i hi
      exact intervalIntegral.integral_nonneg ha.le fun _ _ =>
        mul_nonneg hW (sub_nonneg.mpr (hi.le ..))
    · filter_upwards [hp.valid] with i hi
      exact intervalIntegral.integral_mono_on ha.le (hi.hit_anti hW _).intervalIntegrable
        (hi.hit_anti hW _).intervalIntegrable
        (fun t _ => mul_le_mul_of_nonneg_left (hi.hit t k) hW)
    · apply le_of_tendsto_of_tendsto (hc z) ((hp.rank z).const_mul _)
      filter_upwards [hp.valid] with i hi
      rw [mul_assoc, ← smul_eq_mul, ← intervalIntegral.integral_const]
      exact intervalIntegral.integral_mono_on ha.le (hi.hit_anti hW _).intervalIntegrable
        intervalIntegrable_const (fun _ _ =>
          mul_le_mul_of_nonneg_left (sub_le_self _ (hi.nn ..)) hW)
  refine ⟨fd, fun z => integral_le_of_right
    (fun _ _ k => mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (Box.anti S d k) (decay_nn z)) hW) ha ?_⟩
  intro h hh n span
  have data (x) : (h*n*W) * decay x ≤
      c x + right a h n (fun t => W * (limit v p).gap t x) := by
    apply le_of_tendsto_of_tendsto ((hp.rank x).const_mul _)
      ((hc x).add (right_tendsto (fun t => (hp.gap t x).const_mul W) ..))
    filter_upwards [hp.valid] with i hi
    refine le_trans ?_ (add_le_add (right_lower (hi.hit_anti hW _) hh.le span) le_rfl)
    rw [← right_add, mul_assoc, ← right_const]
    exact right_le _ hh.le _ (fun _ => by rw [← mul_add,sub_add_cancel])
  have f (t) := (hp.fade_gap t).mul hW
  have fr := fade_right a hh.le n f
  have low := iter_le S.card (fade_decay.mul (by positivity : 0 ≤ h*n*W))
    (fd.add fr) data z
  rw [iter_add _ fd fr, iter_right _ _ hh.le n f, iter_mul,iter_decay] at low
  dsimp only at low
  rw [mul_assoc, ← right_const a] at low
  refine le_of_add_le_add_right (le_trans ?_ low)
  rw [add_comm,← right_add]
  refine right_le a hh.le n fun t => ?_
  rw [iter_mul, ← mul_add]
  exact mul_le_mul_of_nonneg_left (hp.cube t z) hW

end Profile
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Restrict.Move
