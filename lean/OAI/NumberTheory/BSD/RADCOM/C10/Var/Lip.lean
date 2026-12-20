module

public import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! # Locally Lipschitz germs -/

@[expose] public section
namespace OAI.NumberTheory.BSD.RADCOM.C10

open Set Filter Topology NNReal

variable {X Y Z : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y] [PseudoMetricSpace Z]
  {x : X} {f g : X → Y} {K : ℝ≥0} {s : Set X}

/-- Lipschitz in a neighborhood. -/
def LipAt (f : X → Y) (x : X) : Prop := ∃ s ∈ 𝓝 x, ∃ K, LipschitzOnWith K f s

namespace LipAt

lemma _root_.LipschitzOnWith.lipAt (hf : LipschitzOnWith K f s) (hx : s ∈ 𝓝 x) :
    LipAt f x := ⟨s, hx, K, hf⟩

lemma _root_.LipschitzWith.lipAt (hf : LipschitzWith K f) : LipAt f x :=
  hf.lipschitzOnWith.lipAt univ_mem

lemma id : LipAt id x := LipschitzWith.id.lipAt

lemma const (y : Y) : LipAt (fun _ => y) x := (LipschitzWith.const _).lipAt

lemma continuousAt (hf : LipAt f x) : ContinuousAt f x :=
  let ⟨_, hs, _, h⟩ := hf
  h.continuousOn.continuousAt hs


lemma eventually (hf : LipAt f x) : ∀ᶠ z in 𝓝 x, LipAt f z := by
  obtain ⟨s, hs, K, h⟩ := hf
  filter_upwards [eventually_eventually_nhds.mpr hs] with z hz using h.lipAt hz

lemma congr (hf : LipAt f x) (hfg : f =ᶠ[𝓝 x] g) : LipAt g x := by
  obtain ⟨s, hs, K, h⟩ := hf
  refine ⟨_, inter_mem hs hfg, K, fun y hy z hz => ?_⟩
  rw [← show f y = g y from hy.2, ← show f z = g z from hz.2]
  exact h hy.1 hz.1

lemma _root_.LocallyLipschitz.lipAt (h : LocallyLipschitz f) : LipAt f x :=
  let ⟨_, _, hs, hf⟩ := h x
  hf.lipAt hs

lemma _root_.LocallyLipschitzOn.lipAt (h : LocallyLipschitzOn s f) (hs : s ∈ 𝓝 x) : LipAt f x :=
  let ⟨_, _, ht, hf⟩ := h (mem_of_mem_nhds hs)
  hf.lipAt ((show 𝓝 x ≤ 𝓝[s] x from le_inf le_rfl (le_principal_iff.mpr hs)) ht)

lemma locallyLipschitzOn (h : ∀ x ∈ s, LipAt f x) : LocallyLipschitzOn s f :=
  fun x hx =>
    let ⟨_, hs, _, hf⟩ := h x hx
    ⟨_, _, mem_nhdsWithin_of_mem_nhds hs, hf⟩


lemma comp {p : Y → Z} (hp : LipAt p (f x)) (hf : LipAt f x) :
    LipAt (fun y => p (f y)) x := by
  obtain ⟨t, ht, _, hp⟩ := hp
  have hpre := hf.continuousAt.preimage_mem_nhds ht
  obtain ⟨s, hs, _, hf⟩ := hf
  exact ⟨_, inter_mem hs hpre, _, hp.comp (hf.mono inter_subset_left) fun _ h => h.2⟩

lemma comp_of_eq {p : Y → Z} {y : Y} (hp : LipAt p y) (hf : LipAt f x) (he : f x = y) :
    LipAt (fun y => p (f y)) x := he ▸ hp |>.comp hf

lemma prodMk {p : X → Z} (hf : LipAt f x) (hp : LipAt p x) :
    LipAt (fun y => (f y, p y)) x :=
  let ⟨_, hs, _, hf⟩ := hf
  let ⟨_, ht, _, hp⟩ := hp
  ⟨_, inter_mem hs ht, _, (hf.mono inter_subset_left).prodMk (hp.mono inter_subset_right)⟩

lemma fst {p : X → Y × Z} (hp : LipAt p x) : LipAt (fun y => (p y).1) x :=
  LipschitzWith.prod_fst.lipAt.comp hp

lemma snd {p : X → Y × Z} (hp : LipAt p x) : LipAt (fun y => (p y).2) x :=
  LipschitzWith.prod_snd.lipAt.comp hp


variable {E : Type*} [NormedAddCommGroup E] {p q : X → E}

lemma add (hp : LipAt p x) (hq : LipAt q x) : LipAt (fun y => p y + q y) x :=
  let ⟨_, hs, _, hp⟩ := hp
  let ⟨_, ht, _, hq⟩ := hq
  ⟨_, inter_mem hs ht, _, (hp.mono inter_subset_left).add (hq.mono inter_subset_right)⟩

lemma sub (hp : LipAt p x) (hq : LipAt q x) : LipAt (fun y => p y - q y) x :=
  let ⟨_, hs, _, hp⟩ := hp
  let ⟨_, ht, _, hq⟩ := hq
  ⟨_, inter_mem hs ht, _, (hp.mono inter_subset_left).sub (hq.mono inter_subset_right)⟩

lemma neg (hp : LipAt p x) : LipAt (fun y => -p y) x := by
  simpa using (const 0).sub hp

lemma sum {ι : Type*} {s : Finset ι} {g : ι → X → E} (h : ∀ i ∈ s, LipAt (g i) x) :
    LipAt (fun y => ∑ i ∈ s, g i y) x := by
  classical
  induction s using Finset.induction with
  | empty => simp only [Finset.sum_empty]; exact const _
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a (by simp)).add (ih (fun i hi => h i (by simp [hi])))


variable [NormedSpace ℝ E] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

lemma _root_.ContDiffAt.lipAt {p : E → F} {x : E} (h : ContDiffAt ℝ 1 p x) : LipAt p x :=
  let ⟨_, _, hs, hp⟩ := h.exists_lipschitzOnWith
  hp.lipAt hs

lemma _root_.ContinuousLinearMap.lipAt (L : E →L[ℝ] F) {x : E} : LipAt L x :=
  L.lipschitzWith.lipAt

lemma smul {c : X → ℝ} (hc : LipAt c x) (hp : LipAt p x) : LipAt (fun y => c y • p y) x :=
  (show ContDiffAt ℝ 1 (fun z : ℝ × E => z.1 • z.2) (c x, p x) by fun_prop).lipAt.comp_of_eq
    (hc.prodMk hp) rfl

lemma mul {p q : X → ℝ} (hp : LipAt p x) (hq : LipAt q x) : LipAt (fun y => p y * q y) x :=
  hp.smul hq

lemma clm_apply {L : X → E →L[ℝ] F} (hL : LipAt L x) (hp : LipAt p x) :
    LipAt (fun y => L y (p y)) x :=
  (show ContDiffAt ℝ 1 (fun z : (E →L[ℝ] F) × E => z.1 z.2)
    (L x, p x) by fun_prop).lipAt.comp_of_eq (hL.prodMk hp) rfl

end LipAt
end OAI.NumberTheory.BSD.RADCOM.C10
