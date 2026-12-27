module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Relative.Vertical
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-!
# Ehresmann patching in vertically C¹ charts
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate

set_option autoImplicit false

open Filter Topology

namespace Relative

variable {B T I : Type} [TopologicalSpace B] [TopologicalSpace T]
  {p : T → B} {M : I → Set T} {b : B}

/-- Closed set stable under affine combinations. -/
structure Flat {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Set E) : Prop where
  closed : IsClosed s
  affine {x y z} : x ∈ s → y ∈ s → z ∈ s → ∀ a : ℝ, a • (x - y) + z ∈ s

/-- A chart over the base, putting the markings into affine form. -/
structure Chart (p : T → B) (M : I → Set T) where
  E : Type
  [norm : NormedAddCommGroup E]
  [space : NormedSpace ℝ E]
  [finite : FiniteDimensional ℝ E]
  e : OpenPartialHomeomorph T (B × E)
  proj {x} : x ∈ e.source → (e x).1 = p x
  mark : I → Set E
  flat i : Flat (mark i)
  marked {x} : x ∈ e.source → ∀ i, x ∈ M i ↔ (e x).2 ∈ mark i

attribute [instance] Chart.norm Chart.space Chart.finite

namespace Chart

variable (c : Chart p M) {t : T}

abbrev v (t : T) := (c.e t).2

lemma app (ht : t ∈ c.e.source) (hp : p t = b) :
    c.e t = (b, c.v t) :=
  Prod.ext ((c.proj ht).trans hp) rfl

lemma target (ht : t ∈ c.e.source) (hp : p t = b) :
    (b, c.v t) ∈ c.e.target :=
  c.app ht hp ▸ c.e.map_source ht

lemma symm (ht : t ∈ c.e.source) (hp : p t = b) :
    c.e.symm (b,c.v t) = t := by
  rw [← c.app ht hp, c.e.left_inv ht]

lemma proj_inv {z} (hz : z ∈ c.e.target) : p (c.e.symm z) = z.1 := by
  rw [← c.proj (c.e.map_target hz), c.e.right_inv hz]

def Centered (t : T) : Prop :=
  ∀ i, (c.mark i).Nonempty → t ∈ M i

abbrev change (d : Chart p M) (z : B × c.E) : d.E :=
  d.v (c.e.symm z)

lemma change_v (d : Chart p M) (ht : t ∈ c.e.source) (hp : p t = b) :
    c.change d (b,c.v t) = d.v t :=
  congrArg _ (c.symm ht hp)

end Chart

abbrev Fiber (p : T → B) (b : B)  := ↥(p ⁻¹' {b})

/-- Vertically C¹ manifold charts along a fiber. -/
structure Atlas (p : T → B) (M : I → Set T) (b : B) where
  charts : Set (Chart p M)
  cover (x : Fiber p b) : ∃ c ∈ charts, x.val ∈ c.e.source ∧ c.Centered x
  vert {c d} : c ∈ charts → d ∈ charts → ∀ (x : Fiber p b),
    x.val ∈ c.e.source → x.val ∈ d.e.source → Vert (c.change d) (b,c.v x)

namespace Atlas

variable (a : Atlas p M b)
  {f g : B × Fiber p b → T} {x : Fiber p b} {c : Chart p M}

/-- A compatible local extension of the fiber identity at x. -/
structure Step (x : Fiber p b) (f : B × Fiber p b → T) : Prop where
  center : f (b,x) = x
  cont : ∀ᶠ z in 𝓝 (b,x), ContinuousAt f z
  ok : ∀ᶠ z in 𝓝 (b,x), p (f z) = z.1 ∧ ∀ i, z.2.val ∈ M i → f z ∈ M i
  coords {c : Chart p M} : c ∈ a.charts → x.val ∈ c.e.source →
    ∃ G, Vert G (b,c.v x) ∧ ∀ᶠ z in 𝓝 (b,x), c.v (f z) = G (z.1,c.v z.2)

variable {a}

namespace Step

lemma tendsto (h : a.Step x f) : Tendsto f (𝓝 (b,x)) (𝓝 x.val) :=
  h.center ▸ h.cont.self_of_nhds

lemma congr (h : a.Step x f) (he : f =ᶠ[𝓝 (b,x)] g) : a.Step x g where
  center := he.eq_of_nhds ▸ h.center
  cont := (h.cont.and he.eventuallyEq_nhds).mono fun _ z => z.1.congr z.2
  ok := (h.ok.and he).mono fun _ z => z.2 ▸ z.1
  coords hc hx := by
    obtain ⟨G,hG,ev⟩ := h.coords hc hx
    exact ⟨G,hG,(ev.and he).mono fun _ z => z.2 ▸ z.1⟩

lemma in_src (hx : x.val ∈ c.e.source) :
    ∀ᶠ z : B × Fiber p b in 𝓝 (b,x), z.2.val ∈ c.e.source :=
  (continuous_subtype_val.comp continuous_snd).continuousAt.eventually
    (c.e.open_source.mem_nhds hx)

/-- Build in one chart. -/
lemma of_chart (hc : c ∈ a.charts) (hx : x.val ∈ c.e.source)
    {G : B × c.E → c.E} (hv : Vert G (b,c.v x)) (hg : G (b,c.v x) = c.v x)
    (hf : ∀ᶠ z in 𝓝 (b,x),
      f z = c.e.symm (z.1,G (z.1,c.v z.2)) ∧
      ∀ i, z.2.val ∈ M i → G (z.1,c.v z.2) ∈ c.mark i) :
    a.Step x f := by
  let r := fun z : B × Fiber p b => (z.1,c.v z.2)
  have src : ∀ᶠ z : B × Fiber p b in 𝓝 (b,x), z.2.val ∈ c.e.source :=
    in_src hx
  have rc : ∀ᶠ z in 𝓝 (b,x), ContinuousAt r z :=
    src.mono fun z hz => continuousAt_fst.prodMk
      ((c.e.continuousAt hz).comp (x := z) (f := Subtype.val ∘ Prod.snd) (continuous_subtype_val.comp continuous_snd).continuousAt).snd
  let s := fun z => (z.1, G (r z))
  have sc : ∀ᶠ z in 𝓝 (b,x), ContinuousAt s z :=
    (rc.and (rc.self_of_nhds.eventually hv.cont)).mono fun _ h =>
      continuousAt_fst.prodMk (h.2.comp h.1)
  have ht : ∀ᶠ z in 𝓝 (b,x), s z ∈ c.e.target :=
    sc.self_of_nhds.eventually (c.e.open_target.mem_nhds (by
      change (b,G (b,c.v x)) ∈ _
      rw [hg]; exact c.target hx x.property))
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hf.self_of_nhds.1, hg, c.symm hx x.property]
  · have he : (c.e.symm ∘ s) =ᶠ[𝓝 (b,x)] f := hf.mono fun _ hz => hz.1.symm
    filter_upwards [ht, sc, he.eventuallyEq_nhds] with z hz sc he
    exact ((c.e.symm.continuousAt hz).comp sc).congr he
  · filter_upwards [hf,ht] with z hf ht
    rw [hf.1]
    refine ⟨c.proj_inv ht, fun i hi => (c.marked (c.e.map_target ht) i).mpr ?_⟩
    rw [c.e.right_inv ht]
    exact hf.2 i hi
  intro d hd hx'
  let J := fun z : B × d.E => d.change c (b,z.2)
  have hj : J (b,d.v x) = c.v x := d.change_v c hx' x.property
  have vj : Vert J (b,d.v x) := (a.vert hd hc x hx' hx).freeze (z := (b,d.v x))
  have vk : Vert (fun z => G (z.1, J z)) (b,d.v x) :=
    vj.trans (by rwa [hj])
  have vw := a.vert hc hd x hx hx'
  refine ⟨_, vk.trans (g := c.change d) (by rwa [hj, hg]), ?_⟩
  filter_upwards [hf, in_src hx'] with z hf hz
  unfold J
  rw [hf.1, d.change_v c hz z.2.property]

end Step
end Atlas

namespace Chart

variable (c : Chart p M)

open Classical in
def into (x : Fiber p b) (v : c.E) : Fiber p b :=
  if h : (b,v) ∈ c.e.target then ⟨_, c.proj_inv h⟩ else x

lemma into_val (x : Fiber p b) {v : c.E} (h : (b,v) ∈ c.e.target) :
    (c.into x v).val = c.e.symm (b,v) := by rw [into, _root_.dite_eq_left h]

lemma into_v (x : Fiber p b) {y : Fiber p b} (h : y.val ∈ c.e.source) :
    c.into x (c.v y) = y :=
  Subtype.ext ((c.into_val x (c.target h y.property)).trans (c.symm h y.property))

lemma into_continuousAt (x : Fiber p b) {v : c.E} (h : (b,v) ∈ c.e.target) :
    ContinuousAt (c.into x) v := by
  apply IsInducing.subtypeVal.continuousAt_iff.mpr
  have g : ContinuousAt (fun w => (b,w)) v := continuousAt_const.prodMk continuousAt_id
  exact ((c.e.symm.continuousAt h).comp g).congr
    ((g.eventually (c.e.open_target.mem_nhds h)).mono fun _ hw => (c.into_val x hw).symm)

lemma coord_continuousAt {x : Fiber p b} (h : x.val ∈ c.e.source) :
    ContinuousAt (fun y : Fiber p b => c.v y) x :=
  ((c.e.continuousAt h).comp continuous_subtype_val.continuousAt).snd

open Classical in
def patch (f : B × Fiber p b → T) (u : c.E → ℝ) (z : B × Fiber p b) : T :=
  if z.2.val ∈ c.e.source ∧ u (c.v z.2) ≠ 0 then
    c.e.symm (z.1, u (c.v z.2) • (c.v z.2 - c.v (f z)) + c.v (f z))
  else f z

end Chart

namespace Atlas

variable {a : Atlas p M b} {c : Chart p M}
  {f : B × Fiber p b → T} {x : Fiber p b} {u : c.E → ℝ}

namespace Step

lemma patch_here (hc : c ∈ a.charts) (hx : x.val ∈ c.e.source)
    (hu : ∀ᶠ v in 𝓝 (c.v x), u v = 1) :
    a.Step x (c.patch f u) := by
  refine of_chart hc hx Vert.id rfl ?_
  filter_upwards [in_src hx,
    continuousAt_snd.eventually ((c.coord_continuousAt hx).eventually hu)]
    with z hz hv
  exact ⟨by rw [Chart.patch, _root_.ite_eq_left ⟨hz,by rw [hv]; exact one_ne_zero⟩, hv,
    one_smul, sub_add_cancel], fun i => (c.marked hz i).mp⟩

lemma patch_overlap (h : a.Step x f) (hc : c ∈ a.charts) (hx : x.val ∈ c.e.source)
    (hu : ContDiff ℝ 1 u) : a.Step x (c.patch f u) := by
  obtain ⟨G,hG,ev⟩ := h.coords hc hx
  have blend : ContDiff ℝ 1 (fun z : c.E × c.E => u z.1 • (z.1 - z.2) + z.2) := by fun_prop
  refine of_chart hc hx (hG.adjust blend) ?_ ?_
  · rw [← ev.self_of_nhds, h.center, sub_self, smul_zero, zero_add]
  filter_upwards [in_src hx, h.tendsto.eventually (c.e.open_source.mem_nhds hx),
    h.ok, ev] with z hz hz' hok he
  rw [← he]
  constructor
  · by_cases hv : u (c.v z.2) = 0
    · rw [Chart.patch, _root_.ite_eq_right (fun hn => hn.2 hv), hv, zero_smul, zero_add,
        c.symm hz' hok.1]
    · rw [Chart.patch, _root_.ite_eq_left ⟨hz,hv⟩]
  · intro i hi
    have hm := (c.marked hz' i).mp (hok.2 i hi)
    exact (c.flat i).affine ((c.marked hz i).mp hi) hm hm _

end Step

variable (a)

def CanPatch (s : Set (Fiber p b)) : Prop :=
  ∀ f, ∃ g, ∀ x : Fiber p b, a.Step x f ∨ x ∈ s → a.Step x g

open Metric

lemma canPatch_near [T2Space (Fiber p b)] (x : Fiber p b) :
    ∃ s ∈ 𝓝 x, a.CanPatch s := by
  obtain ⟨c,hc,hx,-⟩ := a.cover x
  obtain ⟨r,hr,hr'⟩ : ∃ r : ℝ, 0 < r ∧ closedBall (c.v x) r ⊆ {v | (b,v) ∈ c.e.target} :=
    nhds_basis_closedBall.mem_iff.mp
      ((continuous_const.prodMk continuous_id).continuousAt
        (c.e.open_target.mem_nhds (c.target hx x.property)))
  let s := c.into x '' closedBall (c.v x) r
  have hs : IsClosed s := ((isCompact_closedBall _ _).image_of_continuousOn
    fun _ hv => (c.into_continuousAt x (hr' hv)).continuousWithinAt).isClosed
  let φ : ContDiffBump (c.v x) := ⟨r/2,r,half_pos hr,half_lt_self hr⟩
  refine ⟨_, inter_mem (continuous_subtype_val.continuousAt (c.e.open_source.mem_nhds hx))
    ((c.coord_continuousAt hx).eventually φ.eventuallyEq_one.eventuallyEq_nhds),
    fun f => ⟨c.patch f φ, ?_⟩⟩
  rintro y (hy | ⟨hy,hφ⟩)
  · by_cases hy' : y ∈ s
    · obtain ⟨v,hv,rfl⟩ := hy'
      refine hy.patch_overlap hc ?_ (φ.contDiff (n := 1))
      rw [c.into_val x (hr' hv)]
      exact c.e.map_target (hr' hv)
    refine hy.congr ?_
    filter_upwards [continuousAt_snd.eventually (hs.isOpen_compl.mem_nhds hy')]
      with z hz
    rw [Chart.patch, _root_.ite_eq_right]
    rintro ⟨hz',hφ⟩
    refine hz ⟨_, ball_subset_closedBall ?_, c.into_v x hz'⟩
    exact φ.support_eq ▸ (show _ ∈ Function.support φ from hφ)
  · exact Step.patch_here hc hy hφ

lemma patched [T2Space (Fiber p b)] {s : Set (Fiber p b)} (hs : IsCompact s) :
    ∃ f, ∀ x ∈ s, a.Step x f := by
  have h : a.CanPatch s := by
    refine hs.induction_on (p := a.CanPatch) ?_ ?_ ?_ ?_
    · exact fun f => ⟨f, fun _ h => h.resolve_right (by simp)⟩
    · intro s t h ih f
      obtain ⟨g,hg⟩ := ih f
      exact ⟨g, fun x hx => hg x (hx.imp_right (fun z => h z))⟩
    · intro s t h h' f
      obtain ⟨f',hf⟩ := h f
      obtain ⟨g,hg⟩ := h' f'
      exact ⟨g, fun x hx => hg x (((or_assoc).mpr hx).imp_left (hf x))⟩
    · intro x _
      obtain ⟨t,ht,h⟩ := a.canPatch_near x
      exact ⟨t,nhdsWithin_le_nhds ht,h⟩
  obtain ⟨f,hf⟩ := h (fun z => z.2.val)
  exact ⟨f,fun x hx => hf x (.inr hx)⟩

end Atlas
end Relative
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
