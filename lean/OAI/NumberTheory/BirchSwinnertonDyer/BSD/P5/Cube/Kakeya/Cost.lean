module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Cube.Kakeya.Patches

/-!
Boxes, slicing and ridge covers.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Cube.Kakeya

open Set MeasureTheory
open scoped ENNReal

variable {ι : Type} [Fintype ι]

abbrev Box (ι : Type) := ι → Window

def region (B : Box ι) : Set (ι → ℝ) := univ.pi (fun i => (B i).set)

def size (B : Box ι) := ∏ i, (B i).len

variable {B : Box ι} {v : ι} {x : ι → ℝ}

lemma size_nn (B : Box ι) : 0 ≤ size B := Finset.prod_nonneg (fun _ _ => Window.len_nn _)

omit [Fintype ι] in
lemma region_iff : x ∈ region B ↔ ∀ i, x i ∈ (B i).set := mem_univ_pi

omit [Fintype ι] in
lemma inside {B : Box ι} (h : x ∈ region B) (i : ι) : x i ∈ whole.set :=
  (B i).sub (region_iff.mp h i)

lemma measure_region (B : Box ι) : prob ι (region B) = ENNReal.ofReal (size B) := by
  rw [prob, region, Measure.pi_pi, size, ENNReal.ofReal_prod_of_nonneg]
  · refine Finset.prod_congr rfl fun i _ => ?_
    rw [std, Measure.restrict_apply measurableSet_Ioc, inter_eq_left.mpr (show (B i).set ⊆ Ioc 0 1 from (B i).sub),
      Real.volume_Ioc,Window.len]
  · exact fun _ _ => Window.len_nn _

def full (ι : Type) : Box ι := fun _ => whole

lemma size_full (ι : Type) [Fintype ι] : size (full ι) = 1 := by
  simp [size,full,whole,Window.len_all]

lemma full_ae : ∀ᵐ x ∂prob ι, x ∈ region (full ι) := by
  rw [prob_def]
  have hu := ae_restrict_mem (μ := volume) (measurableBox (unit ι))
  exact hu.mono fun x hx => region_iff.mpr hx

open Function

section

variable [DecidableEq ι]

omit [Fintype ι] in
lemma region_update {j : ι} (h : B j = whole) {I : Window} :
    x ∈ region (update B j I) ↔ x ∈ region B ∧ x j ∈ I.set := by
  rw [region_iff,region_iff]
  constructor
  · intro hh
    have hj := hh j
    rw [update_self] at hj
    exact ⟨fun i => by
      by_cases hi : i = j
      · rw [hi,h]
        exact I.sub hj
      · simpa [hi] using hh i,hj⟩
  · rintro ⟨hi,hj⟩ i
    by_cases e : i = j
    · rwa [e,update_self]
    · rw [update_of_ne e]
      exact hi i

lemma size_update {j : ι} (h : B j = whole) (I : Window) :
    size (update B j I) = size B * I.len := by
  unfold size
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ j),update_self]
  congr 1
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ j),h,Window.len_all,mul_one]
  exact Finset.prod_congr rfl fun i hi => by rw [update_of_ne (Finset.mem_erase.mp hi).1]

private lemma resample (v : ι) :
    MeasurePreserving (fun p => update p.1 v (p.2 v)) ((prob ι).prod (prob ι)) (prob ι) := by
  let g (i : ι) : ℝ × ℝ → ℝ := if i = v then Prod.snd else Prod.fst
  have hg i : MeasurePreserving (g i) (std.prod std) std := by
    unfold g
    split
    · exact measurePreserving_snd
    · exact measurePreserving_fst
  have hp := (measurePreserving_pi _ _ hg).comp
    (measurePreserving_arrowProdEquivProdArrow ℝ ℝ ι _ _).symm
  refine Eq.mp ?_ hp
  congr 1
  funext p i
  change g i (p.1 i, p.2 i) = _
  by_cases e : i = v <;> simp [g,e]

lemma slice (hv : B v = whole) {S : Set (ι → ℝ)} (hs : MeasurableSet S)
    {w : ℝ} (hw : 0 ≤ w)
    (h : ∀ x ∈ region B, volume {y | update x v y ∈ S} ≤ ENNReal.ofReal w) :
    (prob ι).real (region B ∩ S) ≤ size B * w := by
  have mb : MeasurableSet (region B) := MeasurableSet.univ_pi (fun _ => measurableSet_Ioc)
  rw [measureReal_def, ← ENNReal.toReal_ofReal (mul_nonneg (size_nn B) hw)]
  apply ENNReal.toReal_mono ENNReal.ofReal_ne_top
  rw [← (resample v).measure_preimage (mb.inter hs).nullMeasurableSet,
    Measure.prod_apply ((mb.inter hs).preimage (resample v).measurable),
    mul_comm (size B), ENNReal.ofReal_mul hw, ← measure_region,
    ← lintegral_indicator_const mb]
  apply lintegral_mono_ae
  filter_upwards [full_ae] with x hx
  by_cases xb : x ∈ region B
  · rw [indicator_of_mem xb]
    have he : MeasurePreserving (fun y => y v) (prob ι) std := measurePreserving_eval _ _
    apply le_trans _ (h x xb)
    exact (measure_mono (fun y hy => hy.2)).trans
      ((he.measure_preimage_le {y | update x v y ∈ S}).trans (Measure.restrict_le_self _))
  · rw [indicator_of_notMem xb]
    refine le_trans (measure_mono (t := ∅) ?_) (measure_empty.le)
    intro y hy
    have hb : update x v (y v) ∈ region B := hy.1
    apply xb
    refine region_iff.mpr fun i => ?_
    by_cases e : i = v
    · rw [e,hv]
      exact inside hx v
    · simpa [e] using region_iff.mp hb i

end

abbrev Output (ι : Type) := (ι → ℝ) → ℤ

def error (B : Box ι) (f g : Output ι) :=
  (prob ι).real {x | x ∈ region B ∧ g x ≠ f x}

/-- Approximation on the box B, support control on the whole cube. -/
def Cover (B : Box ι) (S : Set (ι → ℝ)) (f : Output ι) (c e : ℝ) : Prop :=
  ∃ n : ℕ, (n:ℝ) ≤ c ∧ ∃ g, Ridge n g ∧
    (∀ x ∈ region (full ι), x ∉ S → g x = 0) ∧ error B f g ≤ e

namespace Cover

variable {S S' : Set (ι → ℝ)} {f f' : Output ι} {c c' e e' : ℝ}

lemma exact_ {n : ℕ} (r : Ridge n f) (hc : (n:ℝ) ≤ c)
    (hs : ∀ x, x ∉ S → f x = 0) (he : 0 ≤ e) : Cover B S f c e := by
  refine ⟨n,hc,f,r,fun x _ => hs x,?_⟩
  simpa [error]

lemma zero (hc : 0 ≤ c) (he : 0 ≤ e) : Cover B S 0 c e :=
  exact_ Ridge.zero (by simpa) (fun _ _ => rfl) he

lemma mono (h : Cover B S f c e) (hc : c ≤ c') (he : e ≤ e') :
    Cover B S f c' e' := by
  obtain ⟨n,hn,g,r,s,u⟩ := h
  exact ⟨n,hn.trans hc,g,r,s,u.trans he⟩

lemma enlarge (h : Cover B S f c e) (hs : ∀ x ∈ region (full ι), x ∈ S → x ∈ S') :
    Cover B S' f c e := by
  obtain ⟨n,hn,g,r,s,u⟩ := h
  exact ⟨n,hn,g,r,fun x hx hx' => s x hx (mt (hs x hx) hx'),u⟩

lemma neg (h : Cover B S f c e) : Cover B S (-f) c e := by
  obtain ⟨n,hn,g,r,s,u⟩ := h
  refine ⟨n,hn,-g,r.neg,fun x hx hx' => by simp [s x hx hx'],?_⟩
  simpa [error] using u

lemma add (h : Cover B S f c e) (h' : Cover B S f' c' e') :
    Cover B S (f + f') (c+c') (e+e') := by
  obtain ⟨n,hn,g,r,s,u⟩ := h
  obtain ⟨m,hm,g',r',s',u'⟩ := h'
  refine ⟨n+m, by push_cast; exact add_le_add hn hm, g+g', r.add r',
    fun x hx hx' => by simp [s x hx hx',s' x hx hx'], ?_⟩
  unfold error at *
  apply le_trans _ (add_le_add u u')
  apply le_trans _ (measureReal_union_le _ _)
  refine measureReal_mono ?_
  rintro x ⟨hx,ne⟩
  by_cases he : g x = f x
  · right
    exact ⟨hx, fun he' => ne (congrArg₂ (·+·) he he')⟩
  · left
    exact ⟨hx,he⟩

lemma sum {n : ℕ} {g : ℕ → Output ι} (h : ∀ i < n, Cover B S (g i) c e) :
    Cover B S (∑ i ∈ Finset.range n, g i) (n*c) (n*e) := by
  induction n with
  | zero => simpa using zero le_rfl le_rfl
  | succ n ih =>
    simp only [Finset.sum_range_succ,Nat.cast_succ,add_mul,one_mul]
    exact (ih (fun i hi => h i (by omega))).add (h n (by omega))

lemma gate {B' : Box ι} (h : Cover B' S f c e) (hon : ∀ x ∈ region B', f' x = f x)
    (hoff : ∀ x ∈ region B, x ∉ region B' → f' x = 0)
    (hleak : (prob ι).real {x | x ∈ region B ∧ x ∉ region B' ∧ x ∈ S} ≤ e') :
    Cover B S f' c (e+e') := by
  obtain ⟨n,hn,g,r,s,u⟩ := h
  refine ⟨n,hn,g,r,s,?_⟩
  unfold error at *
  apply le_trans _ (add_le_add u hleak)
  apply le_trans _ (measureReal_union_le _ _)
  refine measureReal_mono ?_
  rintro x ⟨hx,ne⟩
  by_cases hx' : x ∈ region B'
  · left
    rw [hon x hx'] at ne
    exact ⟨hx',ne⟩
  · right
    rw [hoff x hx hx'] at ne
    exact ⟨hx,hx', by_contra fun hs => ne (s x (region_iff.mpr (inside hx)) hs)⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Cube.Kakeya.Cover
