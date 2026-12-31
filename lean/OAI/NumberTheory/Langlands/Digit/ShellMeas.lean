module

public import OAI.NumberTheory.Langlands.Digit.ShellAPI

/-!
# Shell measurability
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Digit


set_option autoImplicit false

open Set Filter MeasureTheory Real
open scoped Topology

namespace Geometry

variable {X : Type} (g : Geometry X)

@[ext] structure Spot where
  val : X
  ok : g.valid val

variable [Lattice X] [g.Laws]

instance : PseudoMetricSpace g.Spot where
  dist x y := g.rank x.val y.val
  dist_self x := g.rank_self x.ok
  dist_comm _ _ := g.rank_comm ..
  dist_triangle x y z := g.rank_triangle x.ok y.ok z.ok

open Classical in
def see (x : X) : g.Spot := if h : g.valid x then ⟨x,h⟩ else ⟨_,g.valid_std⟩

lemma see_val {x : X} (hx : g.valid x) : (g.see x).val = x := by rw [see, dite_eq_left hx]

lemma dist_see {x y : X} (hx : g.valid x) (hy : g.valid y) :
    dist (g.see x) (g.see y) = g.rank x y := by
  change g.rank _ _ = _
  rw [g.see_val hx, g.see_val hy]

lemma continuous_gap :
    Continuous (fun x : g.Spot × g.Spot => g.gap x.1.val x.2.val) := by
  apply LipschitzWith.continuous (K := 2)
  refine LipschitzWith.of_dist_le_mul (fun x y => ?_)
  rw [Real.dist_eq, NNReal.coe_ofNat, two_mul, Prod.dist_eq]
  exact (g.abs_gap_sub_gap_le x.1.ok x.2.ok y.1.ok y.2.ok).trans
    (add_le_add (le_max_left ..) (le_max_right ..))

lemma continuous_delta :
    Continuous (fun x : ℝ × g.Spot => g.see (g.delta x.1 x.2.val)) := by
  apply (LipschitzWith.uncurry (f := fun s (x : g.Spot) => g.see (g.delta s x.val))
    (Kα := ⟨g.mass, g.mass_nonneg⟩) (Kβ := 1) ?_ ?_).continuous
  · exact fun x => LipschitzWith.of_dist_le_mul fun s t => by
      rw [g.dist_see (g.valid_delta _ x.ok) (g.valid_delta _ x.ok),
        g.rank_delta_delta_same x.ok, mul_comm, Real.dist_eq]
      exact le_rfl
  · exact fun t => LipschitzWith.of_dist_le_mul fun x y => by
      rw [g.dist_see (g.valid_delta _ x.ok) (g.valid_delta _ y.ok),
        g.rank_delta_delta _ x.ok y.ok, NNReal.coe_one, one_mul]
      exact le_rfl

lemma continuous_sup :
    Continuous (fun x : g.Spot × g.Spot => g.see (x.1.val ⊔ x.2.val)) := by
  apply (LipschitzWith.uncurry (f := fun (x y : g.Spot) => g.see (x.val ⊔ y.val))
    (Kα := 1) (Kβ := 1) ?_ ?_).continuous
  · exact fun z => LipschitzWith.of_dist_le_mul fun x y => by
      rw [NNReal.coe_one, one_mul, g.dist_see (g.valid_sup x.ok z.ok) (g.valid_sup y.ok z.ok)]
      exact g.rank_sup_le x.ok y.ok z.ok
  · exact fun z => LipschitzWith.of_dist_le_mul fun x y => by
      rw [NNReal.coe_one, one_mul, g.dist_see (g.valid_sup z.ok x.ok) (g.valid_sup z.ok y.ok),
        sup_comm _ x.val, sup_comm _ y.val]
      exact g.rank_sup_le x.ok y.ok z.ok

lemma continuous_inf :
    Continuous (fun x : g.Spot × g.Spot => g.see (x.1.val ⊓ x.2.val)) := by
  apply (LipschitzWith.uncurry (f := fun (x y : g.Spot) => g.see (x.val ⊓ y.val))
    (Kα := 1) (Kβ := 1) ?_ ?_).continuous
  · exact fun z => LipschitzWith.of_dist_le_mul fun x y => by
      rw [NNReal.coe_one, one_mul, g.dist_see (g.valid_inf x.ok z.ok) (g.valid_inf y.ok z.ok)]
      exact g.rank_inf_le x.ok y.ok z.ok
  · exact fun z => LipschitzWith.of_dist_le_mul fun x y => by
      rw [NNReal.coe_one, one_mul, g.dist_see (g.valid_inf z.ok x.ok) (g.valid_inf z.ok y.ok),
        inf_comm _ x.val, inf_comm _ y.val]
      exact g.rank_inf_le x.ok y.ok z.ok

end Geometry

namespace ShellProof

variable {p : ℕ} [Fact p.Prime] {M : Type} [AddCommGroup M] [Module (AinfC p) M]
variable {a b h k : ℝ} {U V : Shell p M}

local notation "fb" => fiber p M
local notation "sh" => shellOn p M a b
local notation "μ" => volume.restrict (Ioc a b)

/-- Sampling fact deferred. -/
class Sampling : Prop where
  meas {E : Type} [PseudoMetricSpace E] {a b : ℝ} {f : ℝ → E} :
    StepOn f (Ioc a b) → AEStronglyMeasurable f (volume.restrict (Ioc a b))
  sample {E : Type} [PseudoMetricSpace E] {a b : ℝ} {f : ℝ → E} :
    AEStronglyMeasurable f (volume.restrict (Ioc a b)) →
    ∃ σ : ℕ → ℝ → ℝ, (∀ n, StepOn (σ n) (Ioc a b)) ∧
      (∀ n, MapsTo (σ n) (Ioc a b) (Ioc a b)) ∧
      ∀ᵐ x ∂volume.restrict (Ioc a b), Tendsto (fun n => f (σ n x)) atTop (𝓝 (f x))

lemma pairBound (hU : IsShellOn U a b) (hV : IsShellOn V a b) :
    ∃ h k, h ≤ k ∧ BetweenOn h k U a b ∧ BetweenOn h k V a b := by
  obtain ⟨s,t,hu⟩ := hU.bounded
  obtain ⟨s',t',hv⟩ := hV.bounded
  exact ⟨min 0 (min s s'), max 0 (max t t'), by order, hu.mono (by order) (by order),
    hv.mono (by order) (by order)⟩

variable [FiberFacts p M] [Sampling]

omit [Sampling] in
lemma meas_lim {V : ℕ → Shell p M}
    (hu : ∀ u ∈ Ioc a b, IsLat (U u)) (hv : ∀ n, ∀ u ∈ Ioc a b, IsLat (V n u))
    (hm : ∀ n, AEStronglyMeasurable (fun u => (fb).see (V n u)) μ)
    (ht : ∀ᵐ u ∂μ, Tendsto (fun n => (fb).rank (V n u) (U u)) atTop (𝓝 0)) :
    AEStronglyMeasurable (fun u => (fb).see (U u)) μ := by
  apply aestronglyMeasurable_of_tendsto_ae atTop hm
  filter_upwards [ht, ae_restrict_mem measurableSet_Ioc] with u ht h
  rw [tendsto_iff_dist_tendsto_zero]
  simpa only [(fb).dist_see (hv _ u h) (hu u h)] using ht

lemma meas (hU : IsShellOn U a b) :
    AEStronglyMeasurable (fun u => (fb).see (U u)) μ :=

  let ⟨_,hs,hv,ht⟩ := hU.approx
  meas_lim (fun _ => hU.isLat) hv (fun n => Sampling.meas ((hs n).map _)) ht

lemma sample (hu : ∀ u ∈ Ioc a b, IsLat (U u))
    (hm : AEStronglyMeasurable (fun u => (fb).see (U u)) μ) :
    ∃ σ : ℕ → ℝ → ℝ, (∀ n, StepOn (σ n) (Ioc a b)) ∧
      (∀ n, MapsTo (σ n) (Ioc a b) (Ioc a b)) ∧
      ∀ᵐ u ∂μ, Tendsto (fun n => (fb).rank (U (σ n u)) (U u)) atTop (𝓝 0) := by
  obtain ⟨σ,hs,hmap,ht⟩ := Sampling.sample hm
  refine ⟨σ,hs,hmap,?_⟩
  filter_upwards [ht, ae_restrict_mem measurableSet_Ioc] with u ht h
  rw [tendsto_iff_dist_tendsto_zero] at ht
  simpa only [(fb).dist_see (hu _ (hmap _ h)) (hu _ h)] using ht

lemma make (hb : ∃ h k, BetweenOn h k U a b)
    (hm : AEStronglyMeasurable (fun u => (fb).see (U u)) μ) : IsShellOn U a b := by
  refine ⟨hb,?_⟩
  obtain ⟨_,_,h⟩ := hb
  obtain ⟨σ,hs,hmap,ht⟩ := sample (fun _ hu => (h hu).isLat) hm
  exact ⟨_, fun n => (hs n).map U, fun n _ hu => (h (hmap n hu)).isLat, ht⟩

lemma of_ae_limit (V : ℕ → Shell p M) (hb : BetweenOn h k U a b)
    (hv : ∀ n, IsShellOn (V n) a b)
    (ht : ∀ᵐ u ∂μ, Tendsto (fun n => (fb).rank (V n u) (U u)) atTop (𝓝 0)) :
    IsShellOn U a b :=
  make ⟨_,_,hb⟩ (meas_lim (fun _ hu => (hb hu).isLat)
    (fun n _ => (hv n).isLat) (fun n => meas (hv n)) ht)

lemma step (hs : StepOn U (Ioc a b)) (hl : ∀ u ∈ Ioc a b, IsLat (U u)) :
    IsShellOn U a b := by
  choose! f g h using fun (x : Raw p M) (hx : IsLat x) =>
    (show ∃ h k, Between h k x from hx)
  obtain ⟨s,hf⟩ := (hs.map f).finite_image.bddBelow
  obtain ⟨t,hg⟩ := (hs.map g).finite_image.bddAbove
  refine make (bounded_iff_bDepth.mpr ⟨s,t,?_⟩) (Sampling.meas (hs.map _))
  exact fun u hu => (h _ (hl u hu)).mono (hf ⟨u,hu,rfl⟩) (hg ⟨u,hu,rfl⟩)

lemma valid_std : IsShellOn (fun _ => std p M) a b :=
  step (StepOn.const _) (fun _ _ => isLat_std ..)

lemma concat {c : ℝ} (hl : IsShellOn U a c) (hr : IsShellOn U c b) : IsShellOn U a b := by
  have hsub : Ioc a b ⊆ Ioc a c ∪ Ioc c b := by
    intro u hu
    exact (le_or_gt u c).imp (fun h => ⟨hu.1,h⟩) (fun h => ⟨h,hu.2⟩)
  obtain ⟨s,t,h⟩ := hl.bounded
  obtain ⟨s',t',h'⟩ := hr.bounded
  refine make ⟨min s s',max t t',?_⟩ (AEStronglyMeasurable.mono_set hsub
    (aestronglyMeasurable_union_iff.mpr ⟨meas hl,meas hr⟩))
  intro u hu
  rcases hsub hu with hl | hr
  · exact h.mono (min_le_left ..) (le_max_left ..) hl
  · exact h'.mono (min_le_right ..) (le_max_right ..) hr

lemma valid_sup (hU : IsShellOn U a b) (hV : IsShellOn V a b) : IsShellOn (U ⊔ V) a b := by
  obtain ⟨_,_,_,hu,hv⟩ := pairBound hU hV
  refine make ⟨_,_,hu.sup hv⟩
    (((fb).continuous_sup.comp_aestronglyMeasurable ((meas hU).prodMk (meas hV))).congr ?_)
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with u h
  rw [(fb).see_val (hU.isLat h), (fb).see_val (hV.isLat h)]
  rfl

lemma valid_inf (hU : IsShellOn U a b) (hV : IsShellOn V a b) : IsShellOn (U ⊓ V) a b := by
  obtain ⟨_,_,_,hu,hv⟩ := pairBound hU hV
  refine make ⟨_,_,hu.inf hv⟩
    (((fb).continuous_inf.comp_aestronglyMeasurable ((meas hU).prodMk (meas hV))).congr ?_)
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with u h
  rw [(fb).see_val (hU.isLat h), (fb).see_val (hV.isLat h)]
  rfl

lemma shift_var {f : ℝ → ℝ} {B : ℝ} (hU : IsShellOn U a b) (hm : AEMeasurable f μ)
    (hb : ∀ u ∈ Ioc a b, |f u| ≤ B) :
    IsShellOn (fun u => shift (f u) (U u)) a b := by
  obtain ⟨s,t,h⟩ := bounded_iff_bDepth.mp hU.bounded
  refine make (bounded_iff_bDepth.mpr ⟨-B+s,B+t+1,?_⟩)
    (((fb).continuous_delta.comp_aestronglyMeasurable
      (hm.aestronglyMeasurable.prodMk (meas hU))).congr ?_)
  · intro u hu
    obtain ⟨hl,hr⟩ := abs_le.mp (hb u hu)
    exact (h hu).shift (by linarith) (by linarith)
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    rw [(fb).see_val (hU.isLat hu)]
    rfl

lemma valid_delta (t : ℝ) (hU : IsShellOn U a b) : IsShellOn (delta t U) a b := by
  refine shift_var (B := |t| * exp (-a)) hU
    (continuous_const.mul (continuous_exp.comp continuous_neg)).measurable.aemeasurable ?_
  intro u hu
  rw [abs_mul, abs_of_pos (exp_pos _)]
  gcongr
  exact hu.1.le

end ShellProof

end OAI.NumberTheory.Langlands.Digit
