module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.Map.Step
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.APIRegularity
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.PastActionAPIMapMoser
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.CommonEmptyDNorm
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Escape.Score
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CEFEPolynomial
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.CommonEmptyFrameLimits
import Mathlib.Topology.LocalAtTarget

/-!
# Compact smooth families for evolution on the cylinder

A common move in existence and persistence: when solutions satisfy bounds
through all orders, take limits in the smooth class. Used both for gauge fixing
and (after persistence) for solutions with varying controls / time horizon.

* `Along`: family of smooth fields, joint continuity through an order.
* `Atlas`: a compact family representing every member of some class, up to the
  time in question, with compact control / time parameters.
* `getAtlas`: existence from bounds and a closedness test on smooth families.
  Uses cylinder Ascoli and Seeley estimates; in particular, no regularity
  assumptions *past* the horizon enter the bounds.
* Continuity descent from a compact family; testing limits on closed slabs.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.Map

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped VacuumCollapse.Extensions.Matrix PolyFamily
open Set
open scoped ContDiff FastInstances FastInstances.Normed

variable {E F X Y : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace X] [TopologicalSpace Y]

/-! ## Smooth families -/

structure Along (K : Set (X × ESU)) (n : ℕ∞) (f : X → ESU → E) : Prop where
  cm (x : X) : Cm ESU ∞ (f x)
  upto (w : List (Fin 4)) (hw : w.length ≤ n) :
    ContinuousOn (fun p : X × ESU => Ederivs w (f p.1) p.2) K

abbrev Joint (K : Set (X × ESU)) := Along (E := E) K ⊤

namespace Along
variable {K : Set (X × ESU)} {n : ℕ∞} {f : X → ESU → E}

lemma value (h : Along K n f) :
    ContinuousOn (fun p : X × ESU => f p.1 p.2) K :=
  h.upto [] (by simp)

lemma word (h : Joint K f) (w : List (Fin 4)) :
    ContinuousOn (fun p : X × ESU => Ederivs w (f p.1) p.2) K :=
  h.upto w le_top

lemma mono (h : Along K n f) {s} (hs : s ⊆ K) : Along s n f :=
  ⟨h.cm, fun w hw => (h.upto w hw).mono hs⟩

lemma of_le (h : Along K n f) {m} (hm : m ≤ n) : Along K m f :=
  ⟨h.cm, fun w hw => h.upto w (hw.trans hm)⟩

lemma pull (h : Along K n f) {L : Set (Y × ESU)} {i : Y → X}
    (hi : Continuous i) (hiL : MapsTo (fun p => (i p.1, p.2)) L K) :
    Along L n (fun y => f (i y)) :=
  ⟨fun _ => h.cm _, fun w hw => (h.upto w hw).comp'
    (((hi.comp continuous_fst).prodMk continuous_snd).continuousOn) hiL⟩

lemma fixed {g : ESU → E} (hg : Cm ESU ∞ g) :
    Along K n (fun _ => g) :=
  ⟨fun _ => hg, fun w _ => ((hg.Ederivs w).continuous.comp continuous_snd).continuousOn⟩

lemma deriv_of_succ (h : Along K (n+1) f) (i) :
    Along K n (fun x => Ederiv i (f x)) := by
  refine ⟨fun x => (h.cm x).Ederiv i, fun w hw => ?_⟩
  simpa only [Ederivs, frDs_snoc] using h.upto (w ++ [i]) (by
    simpa using (add_le_add_left hw 1))

lemma deriv (h : Joint K f) (i) :
    Joint K (fun x => Ederiv i (f x)) :=
  (h.of_le le_top).deriv_of_succ i

lemma zero (hf : ∀ x, Cm ESU ∞ (f x))
    (hc : ContinuousOn (fun p : X × ESU => f p.1 p.2) K) : Along K 0 f := by
  refine ⟨hf, fun w hw => ?_⟩
  obtain rfl : w = [] := by simpa using hw
  exact hc

lemma succ (hf : ∀ x, Cm ESU ∞ (f x))
    (hc : ContinuousOn (fun p : X × ESU => f p.1 p.2) K)
    (hd : ∀ i, Along K n (fun x => Ederiv i (f x))) :
    Along K (n+1) f := by
  refine ⟨hf, fun w => ?_⟩
  induction w using List.reverseRecOn with
  | nil => exact fun _ => hc
  | append_singleton w i _ =>
    intro hw
    simp at hw
    simp only [Ederivs, frDs_snoc]
    exact (hd i).upto w hw

lemma finite (h : ∀ k : ℕ, k ≤ n → Along K k f) : Along K n f :=
  ⟨(h 0 (by simp)).cm, fun w hw => (h _ hw).upto w le_rfl⟩

lemma prod (h : Along K n f) {g : X → ESU → F} (hg : Along K n g) :
    Along K n (fun x p => (f x p, g x p)) :=
  ⟨fun x => (h.cm x).prodMk (hg.cm x), fun w hw =>
    ((h.upto w hw).prodMk (hg.upto w hw)).congr (fun _ _ =>
      ESU.isDFrame.frDs_prodMk w ((h.cm _ _).of_le (WithTop.coe_le_coe.mpr le_top))
        ((hg.cm _ _).of_le (WithTop.coe_le_coe.mpr le_top)))⟩

private lemma comp_nat {k : ℕ} (h : Along K k f) {g : E → F}
    (hg : ContDiff ℝ ∞ g) : Along K k (fun x p => g (f x p)) := by
  induction k generalizing E with
  | zero =>
    rw [Nat.cast_zero]
    exact zero (fun x => (h.cm x).postcomp hg) (hg.continuous.comp_continuousOn h.value)
  | succ k ih =>
    rw [Nat.cast_succ] at h ⊢
    refine succ (fun x => (h.cm x).postcomp hg) (hg.continuous.comp_continuousOn h.value)
      (fun i => ?_)
    have e : (fun x => Ederiv i (fun p => g (f x p))) =
        fun x p => fderiv ℝ g (f x p) (Ederiv i (f x) p) :=
      funext fun x => funext fun p =>
        frD_postcomp _ ((h.cm x p).of_le (by decide)) (hg.differentiable (by decide) _) i
    rw [e]
    apply ih ((h.of_le (by simp)).prod (h.deriv_of_succ i))
      (g := fun x : E × E => fderiv ℝ g x.1 x.2)
    exact ((hg.fderiv_right (by simp)).comp contDiff_fst).clm_apply contDiff_snd

lemma comp (h : Along K n f) {g : E → F} (hg : ContDiff ℝ ∞ g) :
    Along K n (fun x p => g (f x p)) :=
  finite (fun _ hk => comp_nat (h.of_le hk) hg)

lemma pi {ι : Type} [Fintype ι] {g : X → ESU → ι → E}
    (h : ∀ i, Along K n (fun x p => g x p i)) : Along K n g := by
  have c (x) : Cm ESU ∞ (g x) := fun p => cmAt_pi.mpr (fun i => (h i).cm x p)
  refine ⟨c, fun w hw => continuousOn_pi.mpr fun i => ((h i).upto w hw).congr (fun _ _ => ?_)⟩
  exact (ESU.isDFrame.frDs_apply w ((c _ _).of_le (WithTop.coe_le_coe.mpr le_top)) i).symm

lemma fst {g : X → ESU → E × F} (h : Along K n g) :
    Along K n (fun x p => (g x p).1) :=
  h.comp contDiff_fst

lemma snd {g : X → ESU → E × F} (h : Along K n g) :
    Along K n (fun x p => (g x p).2) :=
  h.comp contDiff_snd

lemma add (h : Along K n f) {g : X → ESU → E} (hg : Along K n g) : Along K n (f + g) :=
  (h.prod hg).comp (contDiff_fst.add contDiff_snd)

lemma sub (h : Along K n f) {g : X → ESU → E} (hg : Along K n g) : Along K n (f - g) :=
  (h.prod hg).comp (contDiff_fst.sub contDiff_snd)

end Along

/-! ## Compact parametrization of globally bounded fields -/

open Filter

private lemma parameters [ProperSpace E] (B : ℕ → ℝ) :
    ∃ (Z : Type) (_ : TopologicalSpace Z) (_ : CompactSpace Z)
      (v : Z → ESU → E), Joint univ v ∧
        ∀ g, Cm ESU ∞ g → (∀ k, DSup k g univ (B k)) → g ∈ range v := by
  let encode (g : ESU → E) (hg : Cm ESU ∞ g) (w : List (Fin 4)) : C(ESU, E) :=
    ⟨Ederivs w g, (hg.Ederivs w).continuous⟩
  let K := {z | ∃ g hg, (∀ k, DSup k g univ (B k)) ∧ encode g hg = z}
  have hK : IsCompact K := by
    apply IsSeqCompact.isCompact
    intro u hu
    change ∀ j, ∃ g hg, (∀ k, DSup k g univ (B k)) ∧ encode g hg = u j at hu
    choose f hf hb he using hu
    have hn (k) : NiceN ESU k f univ := by
      refine JetBound.of_frNorm le_rfl ESU.isDFrame ?_ ?_
      · exact fun _ _ _ => .of_forall (fun _ => (hf _ _).of_le (WithTop.coe_le_coe.mpr le_top))
      · intro x _
        apply (LocBound.const (B k)).of_le
        exact .of_forall (fun _ i => Finset.sup'_le _ _ fun w hw =>
          hb i k w (mem_frWords.mp hw) _ trivial)
    obtain ⟨φ, hφ, g, hg, h⟩ := ESU.isDFrame.extract_smooth isOpen_univ hn
    have hg' : Cm ESU ∞ g := fun p => hg p trivial

    refine ⟨encode g hg', ⟨g, hg', ?_, rfl⟩, φ, hφ, ?_⟩
    · intro k w hw p hp
      exact le_of_tendsto ((h w).tendsto_at hp).norm (.of_forall fun i => hb (φ i) k w hw p hp)
    · rw [← funext he]
      exact tendsto_pi_nhds.mpr fun w => ContinuousMap.tendsto_iff_tendstoLocallyUniformly.mpr
        (tendstoLocallyUniformlyOn_univ.mp (h w))
  refine ⟨K, inferInstance, isCompact_iff_compactSpace.mp hK, fun x => x.val [], ⟨?_, ?_⟩, ?_⟩
  · rintro ⟨x, g, hg, _, rfl⟩
    exact hg
  · intro w _
    have hc : Continuous fun p : K × ESU => p.1.val w p.2 :=
      ((continuous_apply w).comp (continuous_subtype_val.comp continuous_fst)).eval
        continuous_snd
    apply hc.continuousOn.congr
    rintro ⟨⟨x, g, hg, _, rfl⟩,p⟩ -
    rfl
  · exact fun g hg hb => ⟨⟨encode g hg, g, hg, hb, rfl⟩, rfl⟩

/-! ## Compact models -/

def panel (t : ℝ) := iSlab (Icc (-1) t)

private lemma extend_past {t : ℝ} (ht : 0 ≤ t) {g : ESU → E} (hg : EqOn g 0 (through 0)) :
    EqOn (iSlabExt (-1) t g) g (through t) := by
  intro p hp
  rcases lt_or_ge p.1 (-1) with hw | hw
  · rw [hg ⟨le_trans hw.le (by norm_num), hp.2⟩]
    rw [iSlabExt, slabExt, earlyExt, Seeley.line, ite_eq_right (sub_neg.mpr hw).not_ge]
    apply Finset.sum_eq_zero
    intro j hj
    have hi := (Seeley.touch_bounds (sub_neg.mpr hw) (Seeley.sample_mem hj)).2.1
    have hi' : -1 + Seeley.sample j (p.1 - -1) ≤ 0 := by linarith
    have hm : (-1 + Seeley.sample j (p.1 - -1), p.2) ∈ through 0 := ⟨hi', hp.2⟩
    rw [timeExt_le (hi'.trans ht), halfExt_half hm.2, hg hm, Pi.zero_apply, smul_zero]
  · exact iSlabExt_mem ⟨⟨hw, hp.1⟩, hp.2⟩

/-- Closedness test: a predicate on fields holds on all of a compact smooth
family if it holds on a dense subset. -/
def Persists (P : X → (ESU → E) → Prop) : Prop :=
  ∀ {Z : Type} [TopologicalSpace Z] [CompactSpace Z] {x : Z → X} {f : Z → ESU → E},
    Continuous x → Joint univ f →
    ∀ {s : Set Z}, Dense s → (∀ z ∈ s, P (x z) (f z)) → ∀ z, P (x z) (f z)

/-- Parametrized family representing a class through a time depending on the
base parameter. The useful case has compact `Y`. -/
structure Atlas (t : X → ℝ) (P : X → (ESU → E) → Prop)
    (x : Y → X) (v : Y → ESU → E) : Prop where
  base : Continuous x
  joint : Joint univ v
  valid (y) : P (x y) (v y)
  represents {a f} : P a f → ∃ y, x y = a ∧ EqOn f (v y) (through (t a))

lemma Persists.closed {P : X → (ESU → E) → Prop} (hp : Persists P)
    [CompactSpace Y] {x : Y → X} {v : Y → ESU → E}
    (hx : Continuous x) (hv : Joint univ v) : IsClosed {y | P (x y) (v y)} := by
  let s := {y | P (x y) (v y)}
  let i : closure s → Y := Subtype.val
  let := isCompact_iff_compactSpace.mp (isClosed_closure (s := s)).isCompact
  have hd : DenseRange (inclusion (subset_closure (s := s))) :=
    (denseRange_inclusion_iff _).mpr Subset.rfl
  have hj : Joint univ (fun y => v (i y)) :=
    hv.pull continuous_subtype_val (mapsTo_univ _ _)
  apply isClosed_of_closure_subset
  intro y hy
  refine hp (hx.comp (show Continuous i from continuous_subtype_val)) hj hd ?_ ⟨y, hy⟩
  rintro _ ⟨a, rfl⟩
  exact a.2

/-- Smooth compactness on varying one-sided slabs. Fields smooth globally,
no uniformity needed off the slab. Give bounds relative to a fixed background
matching in the past. -/
lemma getAtlas [CompactSpace X] [HalfTheory] [ProperSpace E]
    (t : X → ℝ) (P : X → (ESU → E) → Prop) {b : ESU → E}
    (hb : Cm ESU ∞ b)
    (h : ∀ {x f}, P x f → 0 ≤ t x ∧ Cm ESU ∞ f ∧ EqOn f b (through 0))
    (hc : ∀ {x f g}, P x f → Cm ESU ∞ g → EqOn f g (through (t x)) → P x g)
    (hp : Persists P)
    (hd : ∀ k, ∃ B : ℝ, ∀ x f, P x f → DSup k (f - b) (panel (t x)) B) :
    ∃ (Z : Type) (_ : TopologicalSpace Z) (_ : CompactSpace Z)
      (x : Z → X) (v : Z → ESU → E), Atlas t P x v := by
  choose B hB using hd
  obtain ⟨U, _, _, v, hv, cov⟩ :=
    parameters (E := E) (fun k => extCost k * max (B k) 0)
  let f (p : X × U) := v p.2 + b
  have hf : Joint univ f :=
    (hv.pull continuous_snd (mapsTo_univ _ _)).add (Along.fixed hb)
  let s := {p | P p.1 (f p)}
  have hs : IsClosed s := hp.closed continuous_fst hf
  refine ⟨s, inferInstance, isCompact_iff_compactSpace.mp hs.isCompact,
    fun p => p.val.1, fun p => f p,
    continuous_subtype_val.fst, hf.pull continuous_subtype_val (mapsTo_univ _ _),
    fun p => p.2, ?_⟩
  intro x g hg
  obtain ⟨ht, cg, eg⟩ := h hg
  let v' := iSlabExt (-1) (t x) (g - b)
  have ext := iSlabExtension (F := E) (show -1 + 1 / 4 ≤ t x by linarith only [ht])
  have hv' : v' ∈ range v := by
    refine cov _ (fun _ => ext.cmAt le_rfl (fun _ _ => cg.sub hb _) _ trivial) ?_
    exact fun k => ext.dSup_le
      (fun _ _ => ((cg.sub hb) _).of_le (WithTop.coe_le_coe.mpr le_top)) (le_max_right _ _)
      (fun w hw p hm => (hB k x g hg w hw p hm).trans (le_max_left _ _))
  obtain ⟨u, e⟩ := hv'
  have he : EqOn v' (g - b) (through (t x)) :=
    extend_past ht (fun _ hm => sub_eq_zero.mpr (eg hm))
  have he' : EqOn g (f (x, u)) (through (t x)) := by
    intro p hm
    change g p = v u p + b p
    rw [e, he hm, Pi.sub_apply, sub_add_cancel]
  exact ⟨⟨(x, u), hc hg (hf.cm _) he'⟩, rfl, he'⟩

/-- Check continuity of an observable on any part of base × spacetime by
pulling back along a compact family (surjective on the part in question). -/
lemma descend {G : Type} [TopologicalSpace G] [CompactSpace Y] [T2Space X]
    {x : Y → X} (hx : Continuous x) {s : Set (X × ESU)} {g : X × ESU → G}
    (hs : ∀ p ∈ s, p.1 ∈ range x)
    (hg : ContinuousOn (fun p : Y × ESU => g (x p.1, p.2)) {p | (x p.1, p.2) ∈ s}) :
    ContinuousOn g s := by
  have h := (hx.isProperMap.prodMap isProperMap_id).restrictPreimage s
  have hu : Function.Surjective (s.restrictPreimage (Prod.map x id)) := by
    rintro ⟨⟨a,p⟩, hp⟩
    obtain ⟨y, rfl⟩ := hs _ hp
    exact ⟨⟨(y,p), hp⟩, rfl⟩
  rw [continuousOn_iff_continuous_domRestrict,
    (h.isClosedMap.isQuotientMap h.continuous hu).continuous_iff]
  exact hg.domRestrict

/-! ## Differentiating on the half-slab -/

section
variable [Adapter.SplitAPI]

lemma through_word {u v : ESU → E} (hu : Cm ESU ∞ u) (hv : Cm ESU ∞ v)
    {t} (e : EqOn u v (through t)) (w) :
    EqOn (Ederivs w u) (Ederivs w v) (through t) := by
  induction w with
  | nil => exact e
  | cons i w ih => exact through_der (hu.Ederivs w) (hv.Ederivs w) ih i

end

def rangeTop (t : X → ℝ) : Set (X × ESU) := {p | p.2 ∈ through (t p.1)}

variable {t : X → ℝ}

lemma Along.congr [Adapter.SplitAPI] {n} {f g : X → ESU → E} (h : Along (rangeTop t) n f)
    (hg : ∀ x, Cm ESU ∞ (g x)) (e : ∀ x, EqOn (f x) (g x) (through (t x))) :
    Along (rangeTop t) n g :=
  ⟨hg, fun w hw => (h.upto w hw).congr (fun _ hp =>
    (through_word (h.cm _) (hg _) (e _) w hp).symm)⟩

open CEFE
open scoped Matrix.Norms.Elementwise FastInstances.Elementwise
sb_fix_matrix

/-- Multiply the derivative row by an input Jacobian. -/
def act (i : Fin 4) (a : Mat 4 4 × Frm E) := ∑ j, a.1 j i • a.2 j

lemma act_smooth (i) : ContDiff ℝ ∞ (act (E := E) i) := by
  unfold act
  fun_prop

lemma act_derivative {f : ESU → E} (hf : Cm ESU ∞ f)
    {m : ESU → ESU} (hm : Cd ESU ESU ∞ m) {p l}
    (hl : frJac ESU ESU ESU.frame ESU.coframe m p = l) (i) :
    Ederiv i (f ∘ m) p = act i (l, fun j => Ederiv j f (m p)) := by
  rw [← hl]
  exact ESU.isDFrame.frD_comp ((hf _).of_le (by decide)) ((hm _).of_le (by decide)) i

lemma Along.precomp [Adapter.SplitAPI] {K : Set (X × ESU)} {f : X → ESU → E}
    (hf : Joint K f) {m : X → ESU → ESU} (hm : ∀ x, Cd ESU ESU ∞ (m x))
    (hc : ContinuousOn (fun p : X × ESU => m p.1 p.2) (rangeTop t))
    (hk : ∀ x p, p ∈ through (t x) → (x, m x p) ∈ K)
    {l : X → ESU → Mat 4 4} (hl : Joint (rangeTop t) l)
    (he : ∀ x p, p ∈ through (t x) →
      frJac ESU ESU ESU.frame ESU.coframe (m x) p = l x p) :
    Joint (rangeTop t) (fun x => f x ∘ m x) := by
  have cm {f : X → ESU → E} (hf : Joint K f) (x) :=
    (hf.cm x).comp (hm x)
  have cv {f : X → ESU → E} (hf : Joint K f) :=
    hf.value.comp' (continuous_fst.continuousOn.prodMk hc) (fun _ hp => hk _ _ hp)
  refine finite ?_
  intro k _
  induction k generalizing f with
  | zero => exact zero (cm hf) (cv hf)
  | succ k ih =>
    rw [Nat.cast_succ]
    refine succ (cm hf) (cv hf) (fun i => ?_)
    have h₁ : Along (rangeTop t) k (fun x p j => Ederiv j (f x) (m x p)) :=
      pi (fun j => ih (hf.deriv j) le_top)
    exact ((((hl.of_le le_top).prod h₁).comp (act_smooth i)).congr
      (fun x => (cm hf x).Ederiv i)
      (fun _ _ hp => (act_derivative (hf.cm _) (hm _) (he _ _ hp) i).symm))

/-! ## Testing on dense parameter subsets -/

variable {s : Set X}

lemma every (hs : Dense s) {P : X → Prop} (hp : IsClosed {x | P x})
    (h : ∀ x ∈ s, P x) (x : X) : P x :=
  closure_minimal (fun _ hx => h _ hx) hp (hs x)

/-- A fixed spatial point, sampled continuously at times through the top. -/
structure Pin (t : X → ℝ) where
  q : S3
  ok : 0 ≤ S3.z q
  r : X → ℝ
  cont : Continuous r
  le (x) : r x ≤ t x

namespace Pin

def loc (i : Pin t) (x : X) : ESU := (i.r x, i.q)
def Wall (i : Pin t) := S3.z i.q = 0

lemma continuous (i : Pin t) : Continuous i.loc := i.cont.prodMk continuous_const

lemma mem (i : Pin t) (x : X) : i.loc x ∈ through (t x) := ⟨i.le x, i.ok⟩

lemma test (i : Pin t) {G : Type} [TopologicalSpace G] {f : X × ESU → G}
    (h : ContinuousOn f (rangeTop t)) :
    Continuous (fun x => f (x, i.loc x)) :=
  h.comp_continuous (continuous_id.prodMk i.continuous) (fun x => i.mem x)

lemma exists_loc (ht : Continuous t) {x p} (hp : p ∈ through (t x)) :
    ∃ i : Pin t, i.loc x = p :=
  ⟨⟨p.2, hp.2, fun y => min p.1 (t y), continuous_const.min ht, fun _ => min_le_right ..⟩,
    Prod.ext (min_eq_left hp.1) rfl⟩

end Pin

lemma every_top (ht : Continuous t) (hs : Dense s)
    {P : X → ESU → Prop}
    (h : ∀ x ∈ s, ∀ p ∈ through (t x), P x p)
    (hp : ∀ i : Pin t, IsClosed {x | P x (i.loc x)}) :
    ∀ x, ∀ p ∈ through (t x), P x p := by
  intro x p hm
  obtain ⟨i, rfl⟩ := Pin.exists_loc ht hm
  exact every hs (hp i) (fun _ hy => h _ hy _ (i.mem _)) x

lemma every_wall (ht : Continuous t) (hs : Dense s)
    {P : X → ESU → Prop}
    (h : ∀ x ∈ s, ∀ p : ESU, p.1 ≤ t x → ESU.z p = 0 → P x p)
    (hp : ∀ i : Pin t, i.Wall → IsClosed {x | P x (i.loc x)}) :
    ∀ x, ∀ p : ESU, p.1 ≤ t x → ESU.z p = 0 → P x p := by
  intro x p hpt hz
  obtain ⟨i, rfl⟩ := Pin.exists_loc ht (wall_mem hpt hz)
  exact every hs (hp i hz) (fun y hy => h y hy _ (i.le y) hz) x

open Adapter

lemma closed_fixes [StabilizerAPI] (q : S3) : IsClosed {a | Fixes (0,q) a} := by
  let L := ((StabilizerAPI.projectAlg_lin (0,q)).mk' _).toContinuousLinearMap
  have e : {a | Fixes (0,q) a} = {a | L a = a} := by
    ext a
    constructor
    · exact fun h => StabilizerAPI.projectAlg_eq h
    · intro h
      change L a = a at h
      rw [← h]
      exact StabilizerAPI.projectAlg_act _ _
  rw [e]
  exact isClosed_eq L.continuous continuous_id

lemma closed_trace [EdgeAPI] (q : S3) : IsClosed {c | traceOne (0,q) c} := by
  let V : Submodule ℝ (Frm LorAlg) :=
    { carrier := {c | traceOne (0,q) c}
      add_mem' := EdgeAPI.traceOne_add
      zero_mem' := EdgeAPI.traceOne_zero _
      smul_mem' := fun r _ => EdgeAPI.traceOne_smul r }
  exact V.closed_of_finiteDimensional

lemma closed_edge [EdgeAPI] (q : S3) : IsClosed {δ | Edge (0,q) δ} := by
  let V : Submodule ℝ Phase :=
    { carrier := {δ | Edge (0,q) δ}
      add_mem' := EdgeAPI.edge_add
      zero_mem' := EdgeAPI.edge_zero _
      smul_mem' := fun r _ => EdgeAPI.edge_smul r }
  exact V.closed_of_finiteDimensional

omit [NormedSpace ℝ E] in
lemma every_before (hs : Dense s) {b : ℝ} {f g : X → ESU → E}
    (hf : ContinuousOn (fun p : X × ESU => f p.1 p.2) (rangeTop (fun _ => b)))
    (hg : ContinuousOn (fun p : X × ESU => g p.1 p.2) (rangeTop (fun _ => b)))
    (h : ∀ x ∈ s, EqOn (f x) (g x) (through b)) (x : X) :
    EqOn (f x) (g x) (through b) := by
  intro p hp
  exact every_top (t := fun _ => b) (P := fun x p => f x p = g x p)
    continuous_const hs (fun _ hy _ hm => h _ hy hm)
    (fun i => isClosed_eq (i.test hf) (i.test hg)) x p hp

lemma Change.dense [EdgeAPI] [StabilizerAPI]
    (ht : Continuous t) (ht' : ∀ x, 0 ≤ t x)
    (hs : Dense s) {v : X → Path} (hv : Joint (rangeTop t) v)
    (h : ∀ x ∈ s, Change (t x) (v x).s (v x).c) (x : X) :
    Change (t x) (v x).s (v x).c := by
  have hv' : Joint (rangeTop (fun _ => 0)) v := hv.mono (fun _ hp => through_mono (ht' _) hp)
  refine ⟨hv.fst.cm x, hv.snd.cm x, ?_, ?_, ?_, ?_, ?_⟩
  · exact every_before hs (g := fun _ => 0) hv'.fst.value continuousOn_const
      (fun _ hy => (h _ hy).zero) x
  · exact every_before hs (g := fun _ => 0) hv'.snd.value continuousOn_const
      (fun _ hy => (h _ hy).zero_c) x
  · exact every_top ht hs (fun _ hy => (h _ hy).fixes)
      (fun i => (closed_fixes i.q).preimage (i.test hv.fst.value)) x
  · exact every_wall ht hs (fun _ hy => (h _ hy).wall)
      (fun i _ => isClosed_eq (i.test hv.fst.value) continuous_const) x
  · exact every_wall ht hs (fun _ hy => (h _ hy).trace)
      (fun i _ => (closed_trace i.q).preimage (i.test hv.snd.value)) x

/-! ## Moving the sample point -/

lemma flat_cd {u : ESU → E} (hu : Cm ESU ∞ u) (p : ESU) :
    ContDiffAt ℝ ∞ (fun z : ℝ × V 4 => u (z.1, sph.toSph z.2)) (p.1, p.2.val) := by
  apply (cmAt_iff_contDiffAt (line ×ᵐ flat 4)).mp
  refine CmAt.comp _ (hu _) (CdAt.prodMk ((cdAt_iff_contDiffAt _ _).mpr contDiffAt_fst)
    (CdAt.comp (P := S3) (N := flat 4) (g := sph.toSph) _ ?_
      ((cdAt_iff_contDiffAt (line ×ᵐ flat 4) (flat 4)).mpr contDiffAt_snd)))
  exact sph.cdAt_toSph (sph.incl_ne_zero p.2)

section
variable [Kinematics] [ChangeAPI]

lemma via_cont : Continuous fun z : TAlg × ESU => via z.1 z.2 := by
  apply Continuous.prodMk
  · exact (smooth_step_time.continuous.comp continuous_fst).add continuous_snd.fst
  · apply continuous_induced_rng.mpr
    exact (mulQL.continuous.comp (smooth_step_space.continuous.comp continuous_fst)).clm_apply
      (continuous_subtype_val.comp continuous_snd.snd)

lemma via_lip {u : ESU → E} (hu : Cm ESU ∞ u)
    {K : Set ESU} {B : Set TAlg} (hK : IsCompact K) (hB : IsCompact B) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ p ∈ K, ∀ a ∈ B, ∀ b ∈ B,
      ‖u (via a p) - u (via b p)‖ ≤ C * ‖a - b‖ := by
  let i (p : ESU) := (p.1, p.2.val)
  let m (z : TAlg × ℝ × V 4) :=
    ((step z.1).1 + z.2.1, mulQL (step z.1).2.val z.2.2)
  have hm : ContDiff ℝ ∞ m :=
    ((smooth_step_time.comp contDiff_fst).add contDiff_snd.fst).prodMk
      ((mulQL.contDiff.comp (smooth_step_space.comp contDiff_fst)).clm_apply contDiff_snd.snd)
  let v := (fun z : ℝ × V 4 => u (z.1, sph.toSph z.2)) ∘ m
  have e (a p) : v (a, i p) = u (via a p) := by
    change u ((via a p).1, sph.toSph (sph.incl (via a p).2)) = _
    rw [sph.toSph_incl]
  have hl : LocallyLipschitzOn (B ×ˢ (i '' K)) v := by
    rintro ⟨a, _⟩ ⟨_, p, _, rfl⟩
    have c : ContDiffAt ℝ ∞ v (a, i p) :=
      ContDiffAt.comp _ (flat_cd hu (via a p)) hm.contDiffAt
    obtain ⟨L, U, hU, h⟩ := (c.of_le (by decide : (1 : ℕ∞ω) ≤ ∞)).exists_lipschitzOnWith
    exact ⟨L, U, mem_nhdsWithin_of_mem_nhds hU, h⟩
  have hi : Continuous i :=
    continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)
  obtain ⟨L, hL⟩ := hl.exists_lipschitzOnWith_of_compact (hB.prod (hK.image hi))
  refine ⟨_, L.coe_nonneg, fun p hp a ha b hb => ?_⟩
  have h := hL.dist_le_mul (a, i p) ⟨ha, mem_image_of_mem _ hp⟩
    (b, i p) ⟨hb, mem_image_of_mem _ hp⟩
  rwa [e, e, dist_prod_same_right, dist_eq_norm, dist_eq_norm] at h

end

/-! ## Geometric expressions -/

namespace Expr

def eD₁ (x : Frm E × Frm (Frm E)) : Frm (Frm E) :=
  fun i j => x.2 i j - sum4 fun k => ESU.gamma i j k • x.1 k

def ed₁ (x : Frm E × Frm (Frm E)) := d₁ (eD₁ x)

def ed₂ (x : Two E × Frm (Two E)) : Tri E :=
  d₂ (fun i => x.2 i - two fun j k => sum4 fun l =>
    ESU.gamma i j l • x.1.get l k + ESU.gamma i k l • x.1.get j l)

def highRow (x : Frm LorAlg × Frm (Frm LorAlg)) :=
  ed₁ x + w11 TAlg.op ESU.A₀ x.1

def connRow (x : TAlg × Frm TAlg) :=
  x.2 + fun i => (ESU.A₀ i).br x.1

def gradRow (x : Frm TAlg × Frm (Frm TAlg)) : Frm (Frm TAlg) :=
  fun i j => eD₁ x i j + (ESU.A₀ i).br (x.1 j)

lemma ed₁_smooth [FiniteDimensional ℝ E] : ContDiff ℝ ∞ (ed₁ (E := E)) := by
  poly_fam

lemma ed₂_smooth [FiniteDimensional ℝ E] : ContDiff ℝ ∞ (ed₂ (E := E)) := by
  poly_fam

lemma highRow_smooth : ContDiff ℝ ∞ highRow := by
  exact ed₁_smooth.add (by poly_fam)

lemma connRow_smooth : ContDiff ℝ ∞ connRow := by
  poly_fam

lemma gradRow_smooth : ContDiff ℝ ∞ gradRow := by
  poly_fam

end Expr

namespace Along

variable {K : Set (X × ESU)}

lemma row {f : X → ESU → E} (h : Joint K f) : Joint K (fun x => Ed (f x)) :=
  pi h.deriv

lemma jet {f : X → ESU → E} (h : Joint K f) :
    Joint K (fun x p => (f x p, Ed (f x) p)) :=
  h.prod h.row

lemma one_form [FiniteDimensional ℝ E] {f : X → ESU → Frm E} (h : Joint K f) :
    Joint K (fun x => Ed₁ (f x)) :=
  h.jet.comp Expr.ed₁_smooth

lemma two_form [FiniteDimensional ℝ E] {f : X → ESU → Two E} (h : Joint K f) :
    Joint K (fun x => Ed₂ (f x)) :=
  h.jet.comp Expr.ed₂_smooth

lemma high_diff {f : X → ESU → Frm LorAlg} (h : Joint K f) :
    Joint K (fun x => highDiff (f x)) :=
  h.jet.comp Expr.highRow_smooth

lemma conn_zero {f : X → ESU → TAlg} (h : Joint K f) :
    Joint K (fun x => connDiff₀ (f x)) :=
  h.jet.comp Expr.connRow_smooth

lemma conn_grad {f : X → ESU → Frm TAlg} (h : Joint K f) :
    Joint K (fun x => connGrad (f x)) :=
  h.jet.comp Expr.gradRow_smooth

lemma split_deriv {f : X → ESU → Split} (h : Joint K f) :
    Joint K (fun x => splitDeriv (f x)) :=
  h.fst.row.prod (h.snd.fst.one_form.prod
    (h.snd.snd.fst.two_form.prod h.snd.snd.snd.one_form))

variable {f : X → ESU → Phase}

lemma phase_a (h : Joint K f) : Joint K (fun x p => (f x p).a) := h.fst

lemma phase_c (h : Joint K f) : Joint K (fun x p => (f x p).c) := h.snd.snd.fst

lemma phase_F (h : Joint K f) : Joint K (fun x p => (f x p).F) := h.snd.snd.snd

lemma to_split (h : Joint K f) : Joint K (fun x => toSplit (f x)) :=
  (fixed I₀_cm).prod (((fixed (cm_const (y := ESU.A₀))).add h.phase_a).prod
    (h.phase_F.prod h.phase_c))

lemma phase_high (h : Joint K f) : Joint K (fun x => high (f x)) :=
  h.phase_c.high_diff.add h.phase_F

lemma to_raw (h : Joint K f) : Joint K (fun x => toRaw (f x)) :=
  (h.to_split.prod h.to_split.split_deriv).comp (g := fun x => x.1.raw x.2.da)
    (by poly_fam)

lemma phase_resid (h : Joint K f) : Joint K (fun x => residual (f x)) :=
  (h.to_split.prod h.to_split.split_deriv).comp (g := fun x => x.1.resDiv x.2 0)
    (by poly_fam)

lemma to_graph (h : Joint K f) : Joint K (fun x => graph (f x)) :=
  h.prod h.phase_a.conn_grad

lemma to_paper [StagePt] (h : Joint K f) (hp : Cm ESU ∞ pump) :
    Joint K (fun x => paper (f x)) :=
  (h.sub (fixed hp)).to_graph

variable [Kinematics] [ChangeAPI]

lemma moving {σ : X → ESU → TAlg} (h : Joint K σ) :
    ContinuousOn (fun p : X × ESU => moved (σ p.1) p.2) K :=
  via_cont.comp_continuousOn (h.value.prodMk continuousOn_snd)

lemma gauging_joint [SplitAPI] {R} {v : X → Path}
    (hv : Joint (rangeTop t) v) (hf : Joint (rangeTop (fun _ => R)) f)
    (h : ∀ x, Input R (t x) (v x)) :
    Joint (rangeTop t) (fun x => gauging (v x).s (v x).c (f x)) := by
  have hs : Joint (rangeTop t) (fun x => (v x).s) := hv.fst
  have hd := hs.prod hs.conn_zero
  have hu : Joint (rangeTop t) (fun x => toRaw (f x) ∘ moved (v x).s) :=
    hf.to_raw.precomp (fun x _ => cdAt_moved le_rfl (hs.cm x _)) hs.moving
      (fun x _ => (h x).mem) (hd.comp smooth_jacWarp)
      (fun x _ hp => jac_moved ((hs.cm x _).of_le (by decide)) ((h x).small _ hp))
  have hw := (hs.prod (hs.conn_zero.prod hu)).comp smooth_warp
  exact (hv.snd.prod (hv.snd.high_diff.prod hw)).comp smooth_resplitAt

end Along

/-! ## Estimates on time slabs -/

open RM MeasureTheory
open scoped Topology

def cost (k : ℕ) (a b : ℝ) := dNorm (F := E) k (iSlabVol (Icc a b))

section
variable {f g : ESU → E} {k : ℕ} {a b : ℝ}

lemma dgood (hf : Cm ESU ∞ f) : DGood k (iSlabVol (Icc a b)) f :=
  DGood.of_iSlab isCompact_Icc (fun _ _ => (hf _).of_le (WithTop.coe_le_coe.mpr le_top))

lemma cost_nonneg : 0 ≤ cost k a b f := dNorm_nonneg

lemma cost_order {l} (h : k ≤ l) : cost k a b f ≤ cost l a b f := dNorm_order h

lemma cost_sub (hf : Cm ESU ∞ f) (hg : Cm ESU ∞ g) :
    cost k a b (f - g) ≤ cost k a b f + cost k a b g :=
  (dgood hf).dNorm_sub (dgood hg)

lemma cost_smul (x : ℝ) : cost k a b (x • f) = ‖x‖ * cost k a b f :=
  dNorm_const_smul _

lemma cost_zero : cost k a b (0 : ESU → E) = 0 := by
  simpa using cost_smul (f := (0 : ESU → E)) (a := a) (b := b) (k := k) 0

lemma cost_neg : cost k a b (-f) = cost k a b f := by
  simpa using cost_smul (f := f) (a := a) (b := b) (k := k) (-1)

lemma cost_mono (hf : Cm ESU ∞ f) {a' b'} (ha : a ≤ a') (hb : b' ≤ b) :
    cost k a' b' f ≤ cost k a b f := by
  apply (dgood hf).dNorm_mono_measure
  apply Measure.restrict_mono _ le_rfl
  exact fun _ h => ⟨Icc_subset_Icc ha hb h.1, h.2⟩

lemma cost_split (hf : Cm ESU ∞ f) (c) :
    cost k a b f ≤ cost k a c f + cost k c b f := by
  apply le_trans _ ((dgood hf).dNorm_add_measure (dgood hf))
  apply ((dgood hf).add_measure (dgood hf)).dNorm_mono_measure
  apply le_trans _ (Measure.restrict_union_le _ _)
  apply Measure.restrict_mono _ le_rfl
  intro p hp

  exact (le_total p.1 c).imp (fun h => ⟨⟨hp.1.1, h⟩, hp.2⟩) (fun h => ⟨⟨h, hp.1.2⟩, hp.2⟩)

lemma cost_congr (h : EqOn f g (iSlab (Icc a b))) : cost k a b f = cost k a b g := by
  apply dNorm_congr
  have hn (r : ℝ) : ∀ᵐ p ∂iSlabVol (Icc a b), p.1 ≠ r :=
    ae_restrict_of_ae (Measure.quasiMeasurePreserving_fst.ae
      (show ∀ᵐ t : ℝ ∂volume, t ≠ r from ae_iff.mpr (by simp)))
  filter_upwards [hn a, hn b, ae_restrict_mem (SlabLaw.ms_half measurableSet_Icc),
    SlabLaw.ae_pos measurableSet_Icc] with p ha hb hp hz
  have hm : Icc a b ∈ 𝓝 p.1 :=
    Icc_mem_nhds (hp.1.1.lt_of_ne (Ne.symm ha)) (hp.1.2.lt_of_ne hb)
  filter_upwards [continuous_fst.continuousAt hm,
    SlabLaw.continuous_z.continuousAt (Ici_mem_nhds hz)] with q hq hq'
  exact h ⟨hq, hq'⟩

end

lemma cost_sup [LocalPWAPI] [FiniteDimensional ℝ E] (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {a b : ℝ}, a + 1 / 4 ≤ b → ∀ {f : ESU → E}, Cm ESU ∞ f →
      DSup k f (iSlab (Icc a b)) (C * cost (k+3) a b f) := by
  obtain ⟨C, hC, g⟩ := slabEstimates E (k+3) 0
  exact ⟨C, zero_le_one.trans hC, fun h _ hf _ hw _ hp =>
    (g h).1.sup (fun _ _ => (hf _).of_le (WithTop.coe_le_coe.mpr le_top))
      (Nat.add_le_add_right hw _) hp⟩

lemma cost_continuous {a b : ℝ} {f : X → ESU → E}
    (hf : Joint (univ ×ˢ iSlab (Icc a b)) f) (k : ℕ) :
    Continuous (fun x => cost k a b (f x)) := by
  unfold cost dNorm
  apply continuous_finsetSum
  exact fun w _ => Escape.continuous_lpNorm (SlabLaw.compact_half isCompact_Icc)
    (SlabLaw.ms_half measurableSet_Icc) (hf.word w)

lemma cost_unit {r} {f : X → ESU → E} (hf : Joint (rangeTop t) f)
    (hr : Continuous r) (hle : ∀ x, r x ≤ t x) (k : ℕ) :
    Continuous (fun x => cost k (r x - 1) (r x) (f x)) := by
  have e (u : ℝ) : Escape.box (u - 1/2) = Icc (u - 1) u := by
    rw [Escape.box, sub_add_cancel]
    ring_nf
  unfold cost
  simp_rw [← e]
  apply Escape.continuous_dNorm_iSlabVol (hr.sub continuous_const)
  simp only [Pi.sub_apply, e]
  exact fun w _ => (hf.word w).mono (fun _ h => ⟨h.1.2.trans (hle _), h.2⟩)

/-! ## Closedness of the gauge -/

section
variable [LocalPWAPI]

lemma Pin.test_gain [FiniteDimensional ℝ F] (i : Pin t) {f : X → ESU → E}
    (hf : Joint (rangeTop t) f) {T : (ESU → E) → ESU → F} (h : HalfGain T) :
    Continuous (fun x => T (f x) (i.loc x)) := by
  rw [continuous_iff_continuousAt]
  intro x
  let g y := f y - f x
  have hg : Joint (rangeTop t) g := hf.sub (Along.fixed (hf.cm x))
  obtain ⟨C, hC, c⟩ := cost_sup (E := F) 0
  obtain ⟨B, hB, b⟩ := h.gain 2
  let d y :=
    cost 2 (i.r y - 1 - 1) (i.r y - 1) (g y) + cost 2 (i.r y - 1) (i.r y) (g y)
  have hd : Continuous d :=
    (cost_unit hg (r := fun y => i.r y - 1) (i.cont.sub continuous_const)
      (fun y => (sub_le_self _ zero_le_one).trans (i.le y)) 2).add
      (cost_unit hg i.cont i.le 2)
  have bound (y) : ‖T (g y) (i.loc y)‖ ≤ C * (B * d y) := by
    apply (c (show i.r y - 1 + 1/4 ≤ i.r y by linarith) (h.cm (hg.cm y)) [] le_rfl _
      ⟨⟨sub_le_self _ zero_le_one, le_rfl⟩, i.ok⟩).trans
    apply mul_le_mul_of_nonneg_left _ hC
    exact (b (sub_le_self _ zero_le_one) (by simp) (hg.cm y)).trans
      (mul_le_mul_of_nonneg_left (cost_split (hg.cm y) _) hB.le)
  have lim : Tendsto (fun y => T (g y) (i.loc y)) (𝓝 x) (𝓝 0) := by
    apply squeeze_zero_norm bound
    rw [show (0 : ℝ) = C * (B * d x) by simp [d, g, cost_zero]]
    exact ((hd.const_mul B).const_mul C).tendsto x
  have lim' := ((h.cm (hf.cm x)).continuous.comp i.continuous).tendsto x
  simpa [ContinuousAt, g, Function.comp_def, h.sub] using lim.add lim'

variable [Primitive] [Recovery]

lemma half_dense (ht : Continuous t) (hs : Dense s)
    {f : X → ESU → Phase} (hf : Joint (rangeTop t) f)
    (h : ∀ x ∈ s, HalfGauged (t x) (f x)) (x) : HalfGauged (t x) (f x) := by
  constructor
  · exact fun _ hp => every_top ht hs (fun _ hy _ hm => (h _ hy).conn hm)
      (fun i => isClosed_eq (i.test_gain hf.phase_a gain_halfA₁) continuous_const) x _ hp
  · exact fun _ hp => every_top ht hs (fun _ hy _ hm => (h _ hy).potential hm)
      (fun i => isClosed_eq (i.test hf.phase_c.value)
        (i.test_gain hf.phase_high gain_halfC₂)) x _ hp

lemma gauged_dense [StagePt] (hp : Cm ESU ∞ pump) (ht : Continuous t) (hs : Dense s)
    {f : X → ESU → Phase} (hf : Joint (rangeTop t) f)
    (h : ∀ x ∈ s, Gauged (t x) (f x)) (x) : Gauged (t x) (f x) :=
  (gauged_iff ((hf.cm x).sub hp)).mpr (half_dense ht hs (hf.sub (Along.fixed hp))
    (fun _ hy => (gauged_iff ((hf.cm _).sub hp)).mp (h _ hy)) x)

end

/-! ## Other conditions -/

lemma every_band (ht : Continuous t) {a : ℝ} (ha : ∀ x, a ≤ t x) (hs : Dense s)
    {P : X → ESU → Prop}
    (h : ∀ x ∈ s, ∀ p ∈ iSlab (Icc a (t x)), P x p)
    (hp : ∀ i : Pin t, IsClosed {x | P x (i.loc x)}) :
    ∀ x, ∀ p ∈ iSlab (Icc a (t x)), P x p := by
  intro x p hm
  let i : Pin t :=
    ⟨p.2, hm.2, fun y => min p.1 (t y), continuous_const.min ht, fun _ => min_le_right ..⟩
  rw [show p = i.loc x from Prod.ext (min_eq_left hm.1.2).symm rfl]
  exact every hs (hp i) (fun y hy => h y hy _ ⟨⟨le_min hm.1.1 (ha y), i.le y⟩, i.ok⟩) x

lemma closed_good (q : S3) : IsClosed {u : Phase | u.Good (0,q)} := by
  let p : ESU := (0,q)
  let test (u : Phase) :=
    ((fun i => (u.a i).act (ESU.I₀ p)), u.b - conjugateB (u.split p))
  have e : {u : Phase | u.Good (0,q)} = {u | test u = 0} := by
    ext
    constructor
    · exact fun h => Prod.ext (funext h.fixes) (sub_eq_zero.mpr h.dual)
    · intro h
      exact ⟨fun i => congrFun (congrArg Prod.fst h) i, sub_eq_zero.mp (congrArg Prod.snd h)⟩
  rw [e]
  apply isClosed_eq _ continuous_const
  unfold test
  poly_fam

section
variable [StagePt]

lemma book_dense [EdgeAPI] (hb : Cm ESU ∞ pump) (ht : Continuous t)
    (ht' : ∀ x, 0 ≤ t x) {a : ℝ} (ha : ∀ x, a ≤ t x)
    (hs : Dense s) {f : X → ESU → Phase} (hf : Joint (rangeTop t) f)
    (h : ∀ x ∈ s, Book a (t x) (f x)) (x) : Book a (t x) (f x) := by
  refine ⟨hf.cm x, ?_, ?_, ?_, ?_⟩
  · exact every_before hs (hf.value.mono (fun _ hp => through_mono (ht' _) hp))
      (hb.continuous.comp continuous_snd).continuousOn (fun _ hy => (h _ hy).before) x
  · refine every_top ht hs (fun _ hy => (h _ hy).good) (fun i => ?_) x
    convert (closed_good i.q).preimage (i.test hf.value) using 1
    ext
    exact ⟨fun g => ⟨g.1, g.2⟩, fun g => ⟨g.1, g.2⟩⟩
  · refine every_wall ht hs (fun _ hy => (h _ hy).wall) (fun i _ => ?_) x
    have cv := i.test (hf.sub (Along.fixed hb)).value
    convert (closed_edge i.q).preimage cv using 1
    ext
    exact ⟨fun g => ⟨g.1, g.2, g.3⟩, fun g => ⟨g.1, g.2, g.3⟩⟩
  · exact every_band ht ha hs (fun _ hy => (h _ hy).actual) (fun i =>
      isClosed_eq (i.test hf.phase_resid.value) continuous_const) x

lemma book_congr [SplitAPI] {a b : ℝ} (ht : 0 ≤ b) {f g}
    (hf : Book a b f) (hg : Cm ESU ∞ g) (e : EqOn f g (through b)) :
    Book a b g where
  smooth := hg
  before := (e.mono (through_mono ht)).symm.trans hf.before
  good p hp := e hp ▸ hf.good p hp
  wall p hp hz := e (wall_mem hp hz) ▸ hf.wall p hp hz
  actual p hp := (residual_congr hf.smooth hg (slab_thick _) e
    (show p ∈ through b from ⟨hp.1.2, hp.2⟩)).symm.trans (hf.actual p hp)

lemma paper_congr [SplitAPI] (hp : Cm ESU ∞ pump) {f g : ESU → Phase}
    (hf : Cm ESU ∞ f) (hg : Cm ESU ∞ g) {b} (e : EqOn f g (through b)) :
    EqOn (paper f) (paper g) (through b) :=
  graph_congr (hf.sub hp) (hg.sub hp) (slab_thick _) (fun _ hm =>
    congrArg (· - _) (e hm))

end

variable [Kinematics] {R ε B : ℝ}

lemma Regular.admissible {r σ c} (h : Regular R r σ c ε B) (he : 0 < ε) :
    Admissible R r σ :=
  ⟨fun _ hp => (h.small _ hp).trans_lt (sub_lt_self _ he),
    fun _ hp => (h.early _ hp).trans_lt (sub_lt_self _ he)⟩

lemma Regular.dense [ChangeAPI] (ht : Continuous t) (hs : Dense s)
    {v : X → Path} (hv : Joint (rangeTop t) v)
    (h : ∀ x ∈ s, Regular R (t x) (v x).s (v x).c ε B)
    (x) : Regular R (t x) (v x).s (v x).c ε B where
  small := every_top ht hs (fun _ hy => (h _ hy).small)
    (fun i => isClosed_le (i.test hv.fst.value).norm continuous_const) x
  early := every_top ht hs (fun _ hy => (h _ hy).early)
    (fun i => isClosed_le (i.test hv.fst.moving).fst continuous_const) x
  low w hw := every_top ht hs (fun _ hy => (h _ hy).low w hw)
    (fun i => (isClosed_le (i.test (hv.fst.word w)).norm continuous_const).inter
      (isClosed_le (i.test (hv.snd.word w)).norm continuous_const)) x

lemma Regular.congr [SplitAPI] {y z : Path} {r}
    (h : Regular R r y.s y.c ε B) (hy : Cm ESU ∞ y) (hz : Cm ESU ∞ z)
    (e : EqOn y z (through r)) : Regular R r z.s z.c ε B := by
  have e₁ : EqOn y.s z.s (through r) := fun _ hp => congrArg Prod.fst (e hp)
  have e₂ : EqOn y.c z.c (through r) := fun _ hp => congrArg Prod.snd (e hp)
  constructor
  · exact fun _ hp => e₁ hp ▸ h.small _ hp
  · intro p hp
    rw [moved, ← e₁ hp]
    exact h.early _ hp
  · intro w hw p hp
    have e₃ : EqOn (Ederivs w y.s) (Ederivs w z.s) (through r) :=
      through_word hy.fst hz.fst e₁ w
    have e₄ : EqOn (Ederivs w y.c) (Ederivs w z.c) (through r) :=
      through_word hy.snd hz.snd e₂ w
    rw [← e₃ hp, ← e₄ hp]
    exact h.low _ hw _ hp

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.Map
