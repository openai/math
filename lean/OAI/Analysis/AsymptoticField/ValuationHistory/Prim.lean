module

public import OAI.Analysis.AsymptoticField.ValuationHistory.Definition
import all OAI.Analysis.AsymptoticField.ValuationHistory.Definition
public import OAI.Analysis.AsymptoticField.Integral
public import OAI.Analysis.AsymptoticField.NI
import OAI.Analysis.AsymptoticField.Magnitude
import OAI.Analysis.AsymptoticField.RepOn.IntegralRep
import OAI.Analysis.AsymptoticField.Hyperfinite.Hyper.Closed
import OAI.Analysis.AsymptoticField.KSet
import Mathlib.MeasureTheory.Integral.Average

/-! # Pointwise maps and primitives

API for `MCad.post`, `ii`, `Traces`, `PrimOn`.

* Postcomposition (under NI hypotheses).
* Integral via ordinary interval integrals (`represents_ii`).
* `norm_ii_le_of_hyper`: use value bounds on open interval
  between moderate hyperreal times. Also `ii_congr_hyper`.
* `Traces.niOn` and `Traces.ii_eq_intervalIntegral` when on such a closed
  interval values trace a curve of Col time (so rapid changes
  in time don't matter). Conversely lift NI curves via
  `ofCurve` (`traces_ofCurve`).
* Primitive as a history via this lift: `prim_apply`, `primOn_prim`.
* `PrimOn.of_quadratic`: increments right to
  first order imply exact primitive. Use this for product rule.
* `ii_map`, `ii_map_hyper`: commutation through internal linear maps
  (`ILinear`). `PrimOn.map` and `PrimOn.bilinear`: linearity and product
  rule taking pointwise identities as input.
-/

open OAI.Analysis.AsymptoticField.Hyperfinite
open scoped OAI.Analysis.NormEstimates

namespace OAI.Analysis.AsymptoticField

@[expose] public noncomputable section

/-!
## Pointwise operation on valued histories

Postcomposition is well defined on modeled càdlàg histories. Even
if an operation is only NI on a set, postcomposition is valid on all
histories taking values in that set.

Using representatives: take a continuous representative of g
and apply it to a history representative (`represents_post`).
Continuity ensures the result is a raw history.
-/

namespace ValuationHistory
open Set Hyper Filter
open scoped Topology FastCol
section

variable [Scale] {X Y : Type} {X₀ Y₀ : ℕ → Type} [Model X X₀] [Model Y Y₀]
  [∀ i, NormedAddCommGroup (X₀ i)] [∀ i, NormedAddCommGroup (Y₀ i)]

namespace MCad

/-- Pointwise postcomposition. -/
@[no_expose]
def post [Nonempty X] [Nonempty Y] (g : X → Y) (f : MCad X) : MCad Y :=
  Classical.epsilon (fun h => ∀ t, h t = g (f t))

variable [NormedAddCommGroup X] [NormedSpace 𝓡 X]
  [∀ i, NormedSpace ℝ (X₀ i)] [ModelNorm X X₀]
  [NormedAddCommGroup Y] [NormedSpace 𝓡 Y]
  [∀ i, NormedSpace ℝ (Y₀ i)] [ModelNorm Y Y₀]
  {g : X → Y} {f : MCad X} {s : Set X}

lemma post_apply_of_mem (hg : NearlyInternalOn g s) (hf : ∀ t, f t ∈ s) (t : Hyper ℝ) :
    post g f t = g (f t) := by
  obtain ⟨g₀, hg₀, hc⟩ := hg.exists_rep_continuous
  let h i := (reprSeq f i).map (g₀ i) (hc i)
  refine Classical.epsilon_spec (p := fun m : MCad Y => ∀ t, m t = g (f t))
    ⟨lift h, lift_apply _ (fun u => ?_)⟩ t
  exact hg₀ (hf _) (Rep.atMk (represents_reprSeq f) u)

@[simp]
lemma post_apply (hg : NearlyInternal g) (f : MCad X) (t : Hyper ℝ) :
    post g f t = g (f t) :=
  post_apply_of_mem hg (fun _ => trivial) t

lemma niOn_post (hg : NearlyInternalOn g s) :
    NearlyInternalOn (post g) {f | ∀ t, f t ∈ s} := by
  apply niOn
  have h : NearlyInternal (fun p : MCad X × Hyper ℝ => p.1 p.2) := by fun_prop
  exact (hg.comp (h.mono (subset_univ _)) (fun _ hp => hp.1 _)).congr
    (fun _ hp => post_apply_of_mem hg hp.1 _)

@[fun_prop]
lemma ni_post (hg : NearlyInternal g) : NearlyInternal (post g) :=
  (niOn_post hg).mono (fun _ _ _ => trivial)

/-- Pointwise postcomposition by an NI linear map. -/
def postCLM (g : X →L[𝓡] Y) (hg : NearlyInternal g) : MCad X →L[𝓡] MCad Y :=
  ({ toFun := post g
     map_add' _ _ := ext fun _ => by simp [post_apply hg]
     map_smul' _ _ := ext fun _ => by simp [post_apply hg]
  } : MCad X →ₗ[𝓡] MCad Y).mkContinuous ‖g‖ fun f =>
    norm_le fun t => by
      change ‖post g f t‖ ≤ _
      rw [post_apply hg]
      exact g.le_opNorm_of_le (norm_apply_le _ _)

@[simp]
lemma postCLM_apply (g : X →L[𝓡] Y) (hg : NearlyInternal g) (f : MCad X) (t : Hyper ℝ) :
    postCLM g hg f t = g (f t) :=
  post_apply hg f t

@[fun_prop]
lemma ni_postCLM (g : X →L[𝓡] Y) (hg : NearlyInternal g) : NearlyInternal (postCLM g hg) :=
  ni_post hg

lemma represents_post {g₀ : ∀ i, X₀ i → Y₀ i} (hg : RepOn g₀ g s) (hc : ∀ i, Continuous (g₀ i))
    {f₀ : ∀ i, Cad (X₀ i)} (hf : Represents f₀ f) (hs : ∀ t, f t ∈ s) :
    Represents (fun i => (f₀ i).map (g₀ i) (hc i)) (post g f) :=
  represents_iff.mpr fun t => by
    rw [post_apply_of_mem ⟨_, hg⟩ hs]
    exact hg (hs _) (Rep.atMk hf _)

/-- Modulate a history by a scalar history. (The scalar action on histories
itself takes a single scalar instead.) -/
def overlay (u : MCad 𝓡) (y : MCad Y) : MCad Y :=
  post (fun p => p.1 • p.2) (u.prod y)

@[simp]
lemma overlay_apply (u : MCad 𝓡) (y : MCad Y) (t : Hyper ℝ) :
    overlay u y t = u t • y t := by
  rw [overlay, post_apply (by fun_prop), prod_apply]

end MCad
end

variable [Scale]
variable {X : Type} {E : ℕ → Type} [Model X E]
variable [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)]
variable [NormedAddCommGroup X] [NormedSpace 𝓡 X] [ModelNorm X E]

/-! ## From local increments to Lipschitz estimates -/

namespace NearlyInternalOn

/-- Slope bound along a clock, given one backward step at each point.
Uses internal maximum attainment. -/
private theorem lip_clock {Z : Type} {Z₀ : ℕ → Type} [Model Z Z₀]
    {s : Set Z} {d : Z → 𝓡} {f : Z → X} {a b : Z}
    (hf : NearlyInternalOn f s) (hs : KSet s) (hd : NearlyInternalOn d s)
    {L : ℝ} (hL : 0 ≤ L)
    (step : ∀ c ∈ s, ∀ ε, L < ε →
      d c = d a ∧ f c = f a ∨ ∃ t ∈ s, d t < d c ∧
        ‖f c - f t‖ ≤ ε * ‖d c - d t‖)
    (hb : b ∈ s) : ‖f b - f a‖ ≤ L * ‖d b - d a‖ := by
  apply ge_of_tendsto ((show Tendsto _root_.id (𝓝[>] L) (𝓝 L) from nhdsWithin_le_nhds).mul_const _)
  filter_upwards [self_mem_nhdsWithin] with M hM
  change L < M at hM
  obtain ⟨ε, hε, he⟩ := exists_between hM
  let z := cpowN (Real.log M)
  have hz : ‖z‖ = M := norm_cpowN_log (hL.trans_lt hM)
  let F c := AsymptoticField.cmag (f c - f a) - z * (d c - d a)
  have n : NearlyInternalOn F s :=
    (ni_cmag.after (hf.sub (.const _))).sub ((NearlyInternalOn.const _).mul (hd.sub (.const _)))
  obtain ⟨c, hc, hc'⟩ := hs.exists_isMaxOn ⟨b, hb⟩ n
  rcases step c hc ε hε with base | ⟨t, ht, lt, lip⟩
  · have zero : F c = 0 := by simp [F, base.1, base.2, cmag_zero]
    have e := norm_mono_cmag (sub_nonpos.mp ((hc' hb).trans_eq zero))
    rwa [norm_mul, hz] at e
  -- A backward step would escape the maximum.
  have v := cmag_add_le (f c - f t) (f t - f a)
  rw [sub_add_sub_cancel] at v
  have i : z * (d c - d t) ≤ AsymptoticField.cmag (f c - f t) := by
    rw [← sub_sub_sub_cancel_right (d c) (d t) (d a), mul_sub]
    refine le_trans ?_ (sub_le_iff_le_add.mpr v)
    rw [← sub_nonneg, sub_sub_sub_comm, sub_nonneg]
    exact hc' ht
  have w := norm_mono (mul_pos (cpowN_pos _) (sub_pos.mpr lt)).le i
  rw [norm_mul, hz, norm_cmag] at w
  exact (mul_lt_mul_of_pos_right he (norm_pos_iff.mpr (sub_ne_zero.mpr lt.ne'))).not_ge
    (w.trans lip) |>.elim

/-- From a backward local slope criterion on an interval. -/
theorem lip_of_local {f : 𝓡 → X} {a b : 𝓡} (hf : NearlyInternalOn f (Icc a b))
    (hab : a ≤ b) {L : ℝ} (hL : 0 ≤ L)
    (h : ∀ c ∈ Ioc a b, ∀ ε : ℝ, L < ε → ∃ t ∈ Ico a c,
      ‖f c - f t‖ ≤ ε * ‖c - t‖) :
    ‖f b - f a‖ ≤ L * ‖b - a‖ := by
  refine lip_clock hf kSet_Icc NearlyInternalOn.id hL ?_ (right_mem_Icc.mpr hab)
  intro c hc ε hε
  rcases hc.1.eq_or_lt with rfl | lt
  · exact .inl ⟨rfl, rfl⟩
  obtain ⟨t, ht, v⟩ := h c ⟨lt, hc.2⟩ ε hε
  exact .inr ⟨t, ⟨ht.1, ht.2.le.trans hc.2⟩, ht.2, v⟩

/-- Remove quadratic error from Lipschitz estimate in col-time. -/
theorem hyper_lip {f : Hyper ℝ → X} {a b : Hyper ℝ} (hf : NearlyInternalOn f (Icc a b))
    (ha : a.Moderate) (hb : b.Moderate) (hab : a ≤ b)
    {L : ℝ} (hL : 0 ≤ L) (C : ℝ)
    (h : ∀ t ∈ Icc a b, ∀ c ∈ Icc a b,
      ‖f c - f t‖ ≤ Max.max L (C * ‖c.col - t.col‖) * ‖c.col - t.col‖) :
    ‖f b - f a‖ ≤ L * ‖b.col - a.col‖ := by
  have d := NearlyInternalOn.hcol NearlyInternalOn.id
    (S := Icc a b) fun _ ht => ha.between hb ht.1 ht.2
  refine lip_clock hf ?_ d hL ?_ (right_mem_Icc.mpr hab)
  · exact kSet_of_ni ((NearlyInternalOn.cut_le (NearlyInternalOn.const _) NearlyInternalOn.id).and
      (NearlyInternalOn.cut_le NearlyInternalOn.id (.const _)))
  have im := ha.image_col_uIcc hb
  rw [uIcc_of_le hab, uIcc_of_le (ha.col_le hb hab)] at im
  intro c hc ε hε
  have hc' := im.subset (mem_image_of_mem col hc)
  rcases hc'.1.eq_or_lt with e | lt
  · left
    exact ⟨e.symm, by simpa [e, sub_eq_zero] using h a (left_mem_Icc.mpr hab) c hc⟩
  -- Otherwise there is strictly earlier col-time as close as needed.
  have close : ∀ᶠ x : 𝓡 in 𝓝 c.col, C * ‖c.col - x‖ ≤ ε :=
    (show Continuous (fun x => C * ‖c.col - x‖) by fun_prop).continuousAt.eventually
      (ge_mem_nhds (by simpa using hL.trans_lt hε))
  obtain ⟨x, hlt, hx, near⟩ := ((eventually_mem_nhdsWithin (a := c.col)
    (s := Iio c.col)).and (mem_nhdsWithin_of_mem_nhds ((le_mem_nhds lt).and close))).exists
  obtain ⟨t, ht, rfl⟩ := im.symm.subset ⟨hx, le_trans (le_of_lt hlt) hc'.2⟩
  right
  exact ⟨t, ht, hlt, (h _ ht _ hc).trans
    (mul_le_mul_of_nonneg_right (max_le hε.le near) (norm_nonneg _))⟩

end NearlyInternalOn
namespace MCad

variable {a b : 𝓡} {x y : Hyper ℝ} {h : 𝓡 → X} {f g : MCad X}

/-! ## Connecting histories and curves -/

section Curves

theorem ofCurve_apply (hh : NearlyInternalOn h (uIcc a b)) (t) :
    ofCurve a b h t = h (clipCol a b t) := by
  let r := reprSeq a
  let s := reprSeq b
  let clock := lift (X := 𝓡) fun i =>
    Cad.mk _ (IsCad.clamp (min (r i) (s i)) (max (r i) (s i)))
  have hc : ∀ u, clock u = clipCol a b u :=
    lift_apply _ fun u => represents_clipCol (represents_reprSeq a) (represents_reprSeq b) u
  have hm u : clock u ∈ uIcc a b := (hc u).symm ▸ clipCol_mem a b u
  exact Classical.epsilon_spec (p := fun f : MCad X => ∀ t, f t = h (clipCol a b t))
    ⟨post h clock, fun u => (post_apply_of_mem hh hm u).trans (congrArg h (hc u))⟩ t

theorem traces_ofCurve (hh : NearlyInternalOn h (uIcc a b)) :
    Traces (ofCurve a b h) h (colRange (uIcc a b)) :=
  fun t ht => by rw [ofCurve_apply hh, clipCol_eq ht]

-- On a moderate hypertime interval where a history traces a Col curve, its raw
-- representative clamped to that interval represents the curve on the corresponding
-- Col interval.
private def held (x y : Hyper ℝ) (F : ∀ i, Cad (E i)) (i) (t : ℝ) : E i :=
  F i (min (max (x.seq i) (y.seq i)) (max (min (x.seq i) (y.seq i)) t))

private theorem represents_held (ht : Traces f h (uIcc x y))
    (hx : x.Moderate) (hy : y.Moderate) {F : ∀ i, Cad (E i)} (hF : Represents F f) :
    RepOn (held x y F) h (uIcc x.col y.col) := by
  intro u a ha hu
  let w : RepresentativeSequence ℝ := fun i =>
    min (max (x.seq i) (y.seq i)) (max (min (x.seq i) (y.seq i)) (u i))
  have hm : mk w ∈ uIcc x y := by
    rw [uIcc, ← x.mk_seq, ← y.mk_seq]
    change min (max (mk x.seq) (mk y.seq)) (max (min (mk x.seq) (mk y.seq)) (mk u)) ∈ _
    exact ⟨le_min (min_le_max ..) (le_max_left ..), min_le_left ..⟩
  have he : (mk w).col = a := by
    have h := projectsTo_mk.mpr hu
    have hr : Represents w (clipCol x.col y.col (mk u)) := represents_clipCol hx.rep hy.rep u
    rw [clipCol_eq (h.mem_colRange ha), h.col] at hr
    exact (projectsTo_mk.mpr hr).col
  rw [← he, ← ht _ hm]
  exact Rep.atMk hF w

theorem Traces.niOn (ht : Traces f h (uIcc x y)) (hx : x.Moderate) (hy : y.Moderate) :
    NearlyInternalOn h (uIcc x.col y.col) :=
  ⟨_, represents_held ht hx hy (represents_reprSeq f)⟩

theorem Traces.niOn_colRange {s} (ht : Traces f h (colRange s)) :
    NearlyInternalOn h s := by
  refine ⟨fun i => reprSeq f i, ?_⟩
  intro u a ha hu
  have h' := projectsTo_mk.mpr hu
  rw [← h'.col, ← ht _ (h'.mem_colRange ha)]
  exact Rep.atMk (represents_reprSeq _) u

omit [∀ i, NormedSpace ℝ (E i)] [NormedSpace 𝓡 X] [ModelNorm X E] in
theorem Traces.mono {s s'} (ht : Traces f h s) (hs : s' ⊆ s) : Traces f h s' :=
  fun t h => ht t (hs h)

end Curves

/-! ## The history integral -/

section Integral

-- Existence via raw integration on a particular choice of representative
-- endpoints. Changing endpoint representatives has negligible effect.

private theorem rapid_ii {r s : RepresentativeSequence ℝ} (hrs : Rapid (s - r))
    (F : ∀ i, Cad (E i)) (hF : PolyGrowth F) :
    Rapid (fun i => Cad.ii (r i) (s i) (F i)) := by
  refine hrs.mul_bound hF (.of_forall fun i => ?_)
  change ‖_‖ ≤ |s i - r i| * _
  exact (Cad.ii (E := E i) (r i) (s i)).le_of_opNorm_le (Cad.norm_ii_le (r i) (s i)) (F i)

private theorem ii_spec (a b : 𝓡) :
    ∀ {r s} {F : ∀ i, Cad (E i)} {f : MCad X}, Represents r a → Represents s b → Represents F f →
      Represents (fun i => ∫ t in r i..s i, F i t) (ii a b f) := by
  unfold ii
  apply @Classical.epsilon_spec (MCad X →L[𝓡] X) (fun L =>
    ∀ {r s} {F : ∀ i, Cad (E i)} {f : MCad X}, Represents r a → Represents s b → Represents F f →
      Represents (fun i => ∫ t in r i..s i, F i t) (L f))
  obtain ⟨u, hu⟩ := exists_represents a
  obtain ⟨v, hv⟩ := exists_represents b
  have hp : PolyGrowth (fun i => Cad.ii (E := E i) (u i) (v i)) :=
    (hv.sub hu).poly.mono (.of_forall fun i => Cad.norm_ii_le _ _)
  obtain ⟨L, hL⟩ := exists_CLM_repOn (X := MCad X) (Y := X) hp
  refine ⟨L, ?_⟩
  intro r s F f hr hs hF
  refine (hL trivial hF).congr_rapid ?_
  apply ((rapid_ii ((hu.eq_iff hr).mp rfl) F hF.poly).add
    (rapid_ii ((hs.eq_iff hv).mp rfl) F hF.poly)).congr
  exact .of_forall fun i => by
    simp only [Pi.add_apply, Pi.sub_apply, Cad.ii_apply]
    rw [eq_sub_iff_add_eq, add_right_comm]
    rw [intervalIntegral.integral_add_adjacent_intervals ((F i).intervalIntegrable _ _)
      ((F i).intervalIntegrable _ _)]
    exact intervalIntegral.integral_add_adjacent_intervals ((F i).intervalIntegrable _ _)
      ((F i).intervalIntegrable _ _)

theorem represents_ii {r s} {F : ∀ i, Cad (E i)}
    (hr : Represents r a) (hs : Represents s b) (hF : Represents F f) :
    Represents (fun i => ∫ t in r i..s i, F i t) (ii a b f) :=
  ii_spec a b hr hs hF

theorem iLinear_ii (a b) : ILinear (ii (X := X) a b) := by
  refine ⟨fun i => Cad.ii (reprSeq a i) (reprSeq b i), fun _ _ _ hF => ?_⟩
  exact represents_ii (represents_reprSeq _) (represents_reprSeq _) hF

@[fun_prop] theorem ni_ii : NearlyInternal (fun p : 𝓡 × 𝓡 × MCad X => ii p.1 p.2.1 p.2.2) :=
  ⟨fun _ p => Cad.ii p.1 p.2.1 p.2.2, fun _ _ _ hp => represents_ii hp.fst hp.snd.fst hp.snd.snd⟩

theorem niOn_ii {Z : Type} {Z₀ : ℕ → Type} [Model Z Z₀] {s : Set Z} {a b : Z → 𝓡}
    {f : Z → MCad X} (ha : NearlyInternalOn a s)
      (hb : NearlyInternalOn b s) (hf : NearlyInternalOn f s) :
    NearlyInternalOn (fun z => ii (a z) (b z) (f z)) s :=
  ni_ii.after (ha.prod (hb.prod hf))

theorem ii_add (a b c : 𝓡) (f : MCad X) : ii a b f + ii b c f = ii a c f :=
  Represents.eq_of_eq
    ((represents_ii (represents_reprSeq a) (represents_reprSeq b) (represents_reprSeq f)).add
    (represents_ii (represents_reprSeq b) (represents_reprSeq c) (represents_reprSeq f)))
    (represents_ii (represents_reprSeq _) (represents_reprSeq _) (represents_reprSeq _))
    (.of_forall fun i => intervalIntegral.integral_add_adjacent_intervals
      ((reprSeq f i).intervalIntegrable _ _) ((reprSeq f i).intervalIntegrable _ _))

@[simp] theorem ii_self (a : 𝓡) (f : MCad X) : ii a a f = 0 := by
  simpa using ii_add a a a f

theorem ii_symm (a b : 𝓡) (f : MCad X) : ii b a f = -ii a b f :=
  eq_neg_of_add_eq_zero_left (by rw [ii_add, ii_self])

theorem ii_sub (a b c : 𝓡) (f : MCad X) : ii a c f - ii a b f = ii b c f := by
  rw [← ii_add a b, add_sub_cancel_left]

open _root_.MeasureTheory in
omit [Scale] in
private theorem raw_exists {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (u v : ℝ) (F : Cad Z) :
    ∃ t, (u ≠ v → t ∈ uIoo u v) ∧ ‖∫ s in u..v, F s‖ ≤ |v - u| * ‖F t‖ := by
  by_cases h : u = v
  · exact ⟨u, by simp [h]⟩
  have p : 0 < |v - u| := abs_pos.mpr (sub_ne_zero.mpr (Ne.symm h))
  obtain ⟨t, ht, w⟩ := exists_setAverage_le (s := uIoo u v)
    (by rw [Real.volume_uIoo]; exact (ENNReal.ofReal_pos.mpr p).ne')
    (by rw [Real.volume_uIoo]; exact ENNReal.ofReal_ne_top)
    ((F.intervalIntegrable u v).norm.def'.mono_set Ioo_subset_Ioc_self)
  refine ⟨t, fun _ => ht, intervalIntegral.norm_integral_le_integral_norm_uIoc.trans ?_⟩
  rw [setAverage_eq, measureReal_def, Real.volume_uIoo, ENNReal.toReal_ofReal p.le, smul_eq_mul,
    inv_mul_le_iff₀ p] at w
  rw [uIoc, integral_Ioc_eq_integral_Ioo]
  exact w

/-- Bound via a sample in the open interval (so we can work one-sided up to a jump). -/
theorem norm_ii_le_of_hyper (hx : x.Moderate) (hy : y.Moderate) {M : ℝ}
    (h : ∀ t ∈ uIoo x y, ‖f t‖ ≤ M) :
    ‖ii x.col y.col f‖ ≤ ‖y.col - x.col‖ * M := by
  rcases eq_or_ne x y with rfl | hne
  · simp
  choose t hm ht using fun i => raw_exists (x.seq i) (y.seq i) (reprSeq f i)
  have ht' : mk t ∈ uIoo x y := by
    change min x y < mk t ∧ mk t < max x y
    transfer i [hne]
    exact hm i hne
  have hrep := represents_ii hx.rep hy.rep (represents_reprSeq f)
  have hpt := Rep.atMk (represents_reprSeq f) t
  have hh := norm_mono_cmag (hrep.cmag.le
    ((hy.rep.sub hx.rep).abs.mul hpt.cmag) (.of_forall ht))
  rw [norm_mul, norm_cmag, norm_abs_eq_norm] at hh
  exact hh.trans (mul_le_mul_of_nonneg_left (h _ ht') (norm_nonneg _))

theorem norm_ii_le {a b : 𝓡} {M : ℝ}
    (h : ∀ t ∈ colRange (uIcc a b), ‖f t‖ ≤ M) :
    ‖ii a b f‖ ≤ ‖b - a‖ * M := by
  obtain ⟨x, hx⟩ := exists_projectsTo a
  obtain ⟨y, hy⟩ := exists_projectsTo b
  rw [← hx.col, ← hy.col] at h ⊢
  apply norm_ii_le_of_hyper hx.moderate hy.moderate
  intro t ht
  have ht : t ∈ uIcc x y := ⟨ht.1.le, ht.2.le⟩
  exact h t ⟨hx.moderate.of_mem_uIcc hy.moderate ht, hx.moderate.col_mem_uIcc hy.moderate ht⟩

theorem opNorm_ii_le (a b : 𝓡) : ‖ii (X := X) a b‖ ≤ ‖b - a‖ :=
  (ii a b).opNorm_le_bound (norm_nonneg _) (fun f =>
    norm_ii_le fun t _ => f.norm_apply_le t)

theorem ii_congr_hyper (hx : x.Moderate) (hy : y.Moderate) (h : EqOn f g (uIoo x y)) :
    ii x.col y.col f = ii x.col y.col g := by
  have H := norm_ii_le_of_hyper (f := f - g) (M := 0) hx hy
    (fun _ ht => by rw [sub_apply, h ht, sub_self, norm_zero])
  simpa [norm_le_zero_iff, sub_eq_zero] using H

theorem ii_congr (h : EqOn f g (colRange (uIcc a b))) : ii a b f = ii a b g := by
  have H := norm_ii_le (f := f - g) (M := 0) (a := a) (b := b)
    (fun _ ht => by rw [sub_apply, h ht, sub_self, norm_zero])
  simpa [norm_le_zero_iff, sub_eq_zero] using H

variable [∀ i, CompleteSpace (E i)]

theorem ii_const (a b : 𝓡) (x : X) : ii a b (const x) = (b - a) • x := by
  refine (represents_ii (represents_reprSeq a) (represents_reprSeq b)
    (Rep.cadConst (represents_reprSeq x))).eq_of_eq
    (((represents_reprSeq b).sub (represents_reprSeq a)).smul (represents_reprSeq x)) ?_
  exact .of_forall fun i => intervalIntegral.integral_const (reprSeq x i)

theorem Traces.ii_eq_intervalIntegral (ht : Traces f h (uIcc x y))
    (hx : x.Moderate) (hy : y.Moderate) :
    ii x.col y.col f = intervalIntegral x.col y.col h := by
  have hp := represents_held ht hx hy (represents_reprSeq f)
  have he (i) : EqOn (held x y (reprSeq f) i) (reprSeq f i) (uIcc (x.seq i) (y.seq i)) :=
    fun z hz => by rw [held, max_eq_right hz.1, min_eq_right hz.2]
  have hc := hp.intervalIntegral_of_integrable hx.rep hy.rep
    (.of_forall fun i => ((reprSeq f i).intervalIntegrable ..).congr
      ((he i).symm.mono Ioc_subset_Icc_self))
  exact (represents_ii hx.rep hy.rep (represents_reprSeq f)).eq_of_eq hc
    (.of_forall fun i => intervalIntegral.integral_congr (he i).symm)

theorem Traces.ii_eq_intervalIntegral_colRange (ht : Traces f h (colRange (uIcc a b))) :
    ii a b f = intervalIntegral a b h := by
  obtain ⟨x, hx⟩ := exists_projectsTo a
  obtain ⟨y, hy⟩ := exists_projectsTo b
  rw [← hx.col, ← hy.col] at ht ⊢
  exact (ht.mono (s' := uIcc x y) fun t h =>
    ⟨hx.moderate.of_mem_uIcc hy.moderate h,
      hx.moderate.col_mem_uIcc hy.moderate h⟩).ii_eq_intervalIntegral
      hx.moderate hy.moderate

end Integral

/-! ## Primitives -/

section Primitive

theorem prim_apply (a b : 𝓡) :
    ∀ (f : MCad X) (t), prim a b f t = ii a (clipCol a b t) f := by
  let F (f : MCad X) := ofCurve a b (fun s => ii a s f)
  have hF (f) (t) : F f t = ii a (clipCol a b t) f :=
    ofCurve_apply (niOn_ii (.const a) .id (.const f)) _
  let L : MCad X →ₗ[𝓡] MCad X := {
    toFun := F
    map_add' := fun _ _ => ext fun t => by rw [add_apply, hF, hF, hF, map_add]
    map_smul' := fun _ _ => ext fun t => by rw [smul_apply, hF, hF, map_smul, RingHom.id_apply]
  }
  have hL (f) : ‖L f‖ ≤ ‖b - a‖ * ‖f‖ := by
    change ‖F f‖ ≤ _
    refine norm_le fun t => ?_
    rw [hF]
    exact (ii _ _).le_of_opNorm_le ((opNorm_ii_le _ _).trans (col_step (clipCol_mem _ _ _))) _
  exact @Classical.epsilon_spec _ (fun P : MCad X →L[𝓡] MCad X =>
    ∀ f t, P f t = ii a (clipCol a b t) f) ⟨L.mkContinuous _ hL, hF⟩

theorem traces_prim (a b : 𝓡) (f : MCad X) :
    Traces (prim a b f) (fun s => ii a s f) (colRange (uIcc a b)) :=
  fun _ ht => by rw [prim_apply, clipCol_eq ht]

theorem primOn_prim (a b : 𝓡) (f : MCad X) :
    PrimOn (prim a b f) f (colRange (uIcc a b)) := by
  intro t ht u hu
  rw [traces_prim _ _ _ t ht, traces_prim _ _ _ u hu]
  exact ii_sub ..

theorem opNorm_prim_le (a b : 𝓡) : ‖prim (X := X) a b‖ ≤ ‖b - a‖ := by
  refine (prim _ _).opNorm_le_bound (norm_nonneg _) fun f => norm_le fun t => ?_
  rw [prim_apply]
  exact (ii _ _).le_of_opNorm_le ((opNorm_ii_le _ _).trans (col_step (clipCol_mem _ _ _))) _

@[fun_prop] theorem ni_prim : NearlyInternal (fun p : 𝓡 × 𝓡 × MCad X => prim p.1 p.2.1 p.2.2) := by
  apply ni
  simp only [prim_apply]
  exact niOn_ii NearlyInternalOn.id.fst.fst
    (ni_clipCol.after (NearlyInternalOn.id.fst.fst.prod
      (NearlyInternalOn.id.fst.snd.fst.prod NearlyInternalOn.id.snd)))
    NearlyInternalOn.id.fst.snd.snd

end Primitive

variable {s : Set (Hyper ℝ)}

namespace PrimOn

omit [ModelNorm X E] in
theorem mono (hf : PrimOn f g s) {s'} (hs : s' ⊆ s) : PrimOn f g s' :=
  fun _ ht _ hu => hf _ (hs ht) _ (hs hu)

theorem congr (hf : PrimOn f g s) (hs : s.OrdConnected)
    (hm : ∀ t ∈ s, t.Moderate)
    {f' g' : MCad X} (he : EqOn f f' s) (he' : EqOn g g' s) :
    PrimOn f' g' s := by
  intro t ht u hu
  rw [← he hu, ← he ht, hf t ht u hu]
  exact ii_congr_hyper (hm _ ht) (hm _ hu)
    (he'.mono (Ioo_subset_Icc_self.trans (hs.uIcc_subset ht hu)))

theorem add (hf : PrimOn f g s) {f' g' : MCad X} (hf' : PrimOn f' g' s) :
    PrimOn (f + f') (g + g') s := by
  intro t ht u hu
  rw [add_apply, add_apply, add_sub_add_comm, hf t ht u hu, hf' t ht u hu, map_add]

theorem sub (hf : PrimOn f g s) {f' g' : MCad X} (hf' : PrimOn f' g' s) :
    PrimOn (f - f') (g - g') s := by
  intro t ht u hu
  rw [sub_apply, sub_apply, sub_sub_sub_comm, hf t ht u hu, hf' t ht u hu, map_sub]

theorem smul (hf : PrimOn f g s) (r : 𝓡) : PrimOn (r • f) (r • g) s := by
  intro t ht u hu
  rw [smul_apply, smul_apply, ← smul_sub, hf t ht u hu, map_smul]

theorem const (x : X) : PrimOn (const x) 0 s := by
  intro t ht u hu
  simp

theorem norm_sub_le (hf : PrimOn f g s) (hx : x ∈ s) (hy : y ∈ s) :
    ‖f y - f x‖ ≤ ‖y.col - x.col‖ * ‖g‖ := by
  rw [hf x hx y hy]
  exact (ii _ _).le_of_opNorm_le (opNorm_ii_le _ _) _

/-- Transfer a derivative relation from Col curves. -/
theorem of_traces [∀ i, CompleteSpace (E i)] {F G : 𝓡 → X}
    (hf : Traces f F s) (hg : Traces g G s) (hs : s.OrdConnected)
    (hm : ∀ t ∈ s, t.Moderate) (hd : ∀ t ∈ s, HasDerivAt F (G t.col) t.col) :
    PrimOn f g s := by
  intro x hx y hy
  have hi := hs.uIcc_subset hx hy
  have hx' := hm x hx
  have hy' := hm y hy
  rw [hf _ hx, hf _ hy, (hg.mono hi).ii_eq_intervalIntegral hx' hy']
  refine (((hg.mono hi).niOn hx' hy').intervalIntegral_eq_sub ((hf.mono hi).niOn hx' hy') ?_).symm
  intro t ht
  obtain ⟨u, hu, rfl⟩ := (hx'.image_col_uIcc hy').symm ▸
    (show t ∈ uIcc x.col y.col from ⟨ht.1.le, ht.2.le⟩)
  exact hd u (hi hu)

/-- Local-to-global primitive criterion. Use increments, to avoid
having to lift a whole calculation with histories to raw coordinates. -/
theorem of_quadratic (hs : s.OrdConnected) (hm : ∀ t ∈ s, t.Moderate)
    (C : ℝ)
    (h : ∀ t ∈ s, ∀ u ∈ s, ‖f u - f t - ii t.col u.col g‖ ≤ C * ‖u.col - t.col‖ ^ 2) :
    PrimOn f g s := by
  let G (t : Hyper ℝ) := f t - ii 0 t.col g
  have n : NearlyInternalOn G s := by
    dsimp only [G]
    refine NearlyInternalOn.sub
      (NearlyInternalOn.atCad (NearlyInternalOn.const f) NearlyInternalOn.id) ?_
    exact niOn_ii (.const 0) (NearlyInternalOn.hcol NearlyInternalOn.id hm) (.const g)
  have sub (t u) : G u - G t = f u - f t - ii t.col u.col g := by
    unfold G
    rw [sub_sub_sub_comm, ii_sub]
  have constant {a b} (ha : a ∈ s) (hb : b ∈ s) (hab : a ≤ b) : G b = G a := by
    have hs' : Icc a b ⊆ s := hs.out ha hb
    refine sub_eq_zero.mp (norm_le_zero_iff.mp ?_)
    refine (NearlyInternalOn.hyper_lip (n.mono hs') (hm _ ha)
      (hm _ hb) hab (le_refl 0) C ?_).trans_eq (zero_mul _)
    intro t ht u hu
    rw [sub]
    refine (h _ (hs' ht) _ (hs' hu)).trans ?_
    rw [sq, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_max_right ..) (norm_nonneg _)
  intro t ht u hu
  rw [← sub_eq_zero, ← sub, sub_eq_zero]
  exact (le_total t u).elim (constant ht hu) (fun h => (constant hu ht h).symm)

end PrimOn

/-! ## Linear and bilinear identities -/

section Linear

variable {Y : Type} {K : ℕ → Type} [Model Y K]
variable [∀ i, NormedAddCommGroup (K i)] [∀ i, NormedSpace ℝ (K i)]
variable [NormedAddCommGroup Y] [NormedSpace 𝓡 Y] [ModelNorm Y K]

/-- Commute through an internal linear map. For finite-dimensional
domain we can typically drop internality hypotheses.
Here we use one to lift to ordinary integration. -/
theorem exists_map_ii [∀ i, CompleteSpace (E i)] [∀ i, CompleteSpace (K i)]
    {L : X → Y} (hL : ILinear L) (f : MCad X) :
    ∃ v : MCad Y, (∀ t, v t = L (f t)) ∧ ∀ a b, ii a b v = L (ii a b f) := by
  refine ⟨_, post_apply hL.ni f, fun a b => ?_⟩
  obtain ⟨P, hP⟩ := hL
  have hV := represents_post hP (fun i => (P i).continuous) (represents_reprSeq f) (fun _ => trivial)
  refine (represents_ii (represents_reprSeq a) (represents_reprSeq b) hV).eq_of_eq
    (hP trivial (represents_ii (represents_reprSeq a)
      (represents_reprSeq b) (represents_reprSeq f))) ?_
  exact .of_forall fun i =>
    (P i).intervalIntegral_comp_comm ((reprSeq f i).intervalIntegrable _ _)

variable [∀ i, CompleteSpace (E i)] [∀ i, CompleteSpace (K i)]

theorem ii_map_hyper {L : X → Y} (hL : ILinear L)
    (hx : x.Moderate) (hy : y.Moderate)
    {v : MCad Y} (h : ∀ t ∈ uIoo x y, v t = L (f t)) :
    ii x.col y.col v = L (ii x.col y.col f) := by
  obtain ⟨_, he, hm⟩ := exists_map_ii hL f
  rw [← hm]
  exact ii_congr_hyper hx hy (fun t ht => (h t ht).trans (he t).symm)

theorem ii_map {L : X → Y} (hL : ILinear L)
    {v : MCad Y} (h : ∀ t ∈ colRange (uIcc a b), v t = L (f t)) :
    ii a b v = L (ii a b f) := by
  obtain ⟨_, he, hm⟩ := exists_map_ii hL f
  rw [← hm]
  exact ii_congr (fun t ht => (h t ht).trans (he t).symm)

theorem PrimOn.map (hf : PrimOn f g s) (hs : s.OrdConnected)
    (hm : ∀ t ∈ s, t.Moderate)
    {L : X →L[𝓡] Y} (hL : ILinear L) {u v : MCad Y}
    (hu : ∀ t ∈ s, u t = L (f t)) (hv : ∀ t ∈ s, v t = L (g t)) :
    PrimOn u v s := by
  intro x hx y hy
  rw [hu x hx, hu y hy, ← map_sub, hf x hx y hy]
  exact (ii_map_hyper hL (hm _ hx) (hm _ hy)
    (fun _ ht => hv _ (hs.uIcc_subset hx hy (Ioo_subset_Icc_self ht)))).symm

variable {Z : Type} {D : ℕ → Type} [Model Z D]
variable [∀ i, NormedAddCommGroup (D i)] [∀ i, NormedSpace ℝ (D i)]
variable [NormedAddCommGroup Z] [NormedSpace 𝓡 Z] [ModelNorm Z D]
variable [∀ i, CompleteSpace (D i)]

/-- Product rule for primitives. Hypotheses allow working on an
interval without tracking operations beyond the interval. -/
theorem PrimOn.bilinear {f f' : MCad X} {g g' : MCad Y}
    (hf : PrimOn f f' s) (hg : PrimOn g g' s) (hs : s.OrdConnected)
    (hm : ∀ t ∈ s, t.Moderate)
    (B : X →L[𝓡] Y →L[𝓡] Z)
    (hl : ∀ y, ILinear (fun x => B x y)) (hr : ∀ x, ILinear (B x))
    {u u' : MCad Z}
    (hu : ∀ t ∈ s, u t = B (f t) (g t))
    (hu' : ∀ t ∈ s, u' t = B (f' t) (g t) + B (f t) (g' t)) :
    PrimOn u u' s := by
  apply PrimOn.of_quadratic hs hm (‖B‖ * ‖f'‖ * ‖g'‖)
  intro x hx y hy
  -- Express the increment with g frozen at the right, f at the left.
  obtain ⟨v, hv, hi⟩ := exists_map_ii (hl (g y)) f'
  obtain ⟨w, hw, hj⟩ := exists_map_ii (hr (f x)) g'
  have e : u y - u x = ii x.col y.col (v + w) := by
    rw [hu y hy, hu x hx, map_add, hi, hj, ← hf x hx y hy, ← hg x hx y hy,
      map_sub, _root_.sub_apply, map_sub, sub_add_sub_cancel]
  -- Now the discrepancy from integrating u' will pick up a second time length,
  -- since f and g are Lipschitz.
  rw [e, ← map_sub]
  rw [sq, ← mul_assoc, mul_comm _ ‖y.col - x.col‖]
  apply norm_ii_le_of_hyper (hm _ hx) (hm _ hy)
  intro t ht
  have ht : t ∈ uIcc x y := Ioo_subset_Icc_self ht
  have ht' := hs.uIcc_subset hx hy ht
  have ht'' := (hm _ hx).col_mem_uIcc (hm _ hy) ht
  have hx' := um_symm (col_step ht'')
  have hy' := um_trans (le_rfl : ‖y.col - x.col‖ ≤ _) hx'
  rw [sub_apply, add_apply, hv, hw, hu' _ ht', add_sub_add_comm, ← map_sub,
    ← _root_.sub_apply, ← map_sub]
  have : IsUltrametricDist Z := ModelVectorSpace.ultraDist
  apply um_add
  · exact (B.le_of_opNorm₂_le_of_le le_rfl (norm_apply_le ..) ((hg.norm_sub_le ht' hy).trans
      (mul_le_mul_of_nonneg_right hy' (norm_nonneg _)))).trans_eq (by ac_rfl)
  · exact (B.le_of_opNorm₂_le_of_le le_rfl
      ((hf.norm_sub_le ht' hx).trans (mul_le_mul_of_nonneg_right hx' (norm_nonneg _)))
      (norm_apply_le ..)).trans_eq (by ac_rfl)

end Linear

end ValuationHistory.MCad

end

end OAI.Analysis.AsymptoticField
