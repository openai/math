module
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.OpenPartialHomeomorph.Composition
public import Mathlib.Topology.OpenPartialHomeomorph.Continuity

/-! # Analytic surfaces: core API

A lightweight chart API for Ad. `HolAt` is a germ condition; `HolOn` thus means
holomorphic *through* the given set (compare `AnalyticOnNhd`). `ÉtAt` is the
local biholomorphism condition. `Patch X Y` is an open partial homeomorphism
holomorphic both ways. Use with ordinary topological space API. For the surface
theory used in the energy estimates, see Ad C.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.RS
open Set Filter Topology Metric

class Surface (X : Type) [TopologicalSpace X] where
  atlas : Set (OpenPartialHomeomorph ℂ X)
  cover (x : X) : ∃ c ∈ atlas, x ∈ c.target
  compat : ∀ {c}, c ∈ atlas → ∀ {d}, d ∈ atlas →
    ∀ {z}, z ∈ c.source → c z ∈ d.target →
    AnalyticAt ℂ (d.symm ∘ c) z

instance : Surface ℂ where
  atlas := {OpenPartialHomeomorph.refl ℂ}
  cover _ := ⟨_, rfl, trivial⟩
  compat := by rintro _ rfl _ rfl; exact fun _ _ ↦ analyticAt_id

variable {X Y Z : Type}
  [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  [Surface X] [Surface Y] [Surface Z]
  {f : X → Y} {s t : Set X} {g : Y → Z} {x : X}

structure HolAt (f : X → Y) (x : X) : Prop where
  continuousAt : ContinuousAt f x
  coord : ∀ {c}, c ∈ Surface.atlas (X:=X) → ∀ {d}, d ∈ Surface.atlas (X:=Y) →
    ∀ {z}, z ∈ c.source → c z = x → f x ∈ d.target →
    AnalyticAt ℂ (d.symm ∘ f ∘ c) z

def HolOn (f : X → Y) (s : Set X) : Prop := ∀ x ∈ s, HolAt f x

@[simp] lemma holAt_id : HolAt id x :=
  ⟨continuousAt_id, by rintro _ hc _ hd z hz rfl; exact Surface.compat hc hd hz⟩

@[simp] lemma holAt_const {y : Y} : HolAt (fun _ ↦ y) x :=
  ⟨continuousAt_const, by intro c _ d _ z _ _ _; change AnalyticAt ℂ (fun _ ↦ d.symm y) z; exact analyticAt_const⟩

lemma holAt_complex {f : ℂ → ℂ} {z : ℂ} : HolAt f z ↔ AnalyticAt ℂ f z :=
  ⟨fun h ↦ h.coord rfl rfl trivial rfl trivial,
    fun h ↦ ⟨h.continuousAt, by rintro _ rfl _ rfl z _ rfl _; exact h⟩⟩

lemma HolAt.congr {f' : X → Y} (hf : HolAt f x) (h : f =ᶠ[𝓝 x] f') :
    HolAt f' x := by
  refine ⟨hf.continuousAt.congr h, ?_⟩
  rintro c hc d hd z hz rfl hz'
  refine (hf.coord hc hd hz rfl (h.eq_of_nhds.symm ▸ hz')).congr ?_
  filter_upwards [(c.continuousAt hz).eventually h] with w hw using congrArg d.symm hw

lemma HolAt.comp (hg : HolAt g (f x)) (hf : HolAt f x) : HolAt (g ∘ f) x := by
  refine ⟨hg.continuousAt.comp hf.continuousAt, ?_⟩
  rintro c hc d hd z hz rfl hz'
  obtain ⟨e,he,hy⟩ := Surface.cover (f (c z))
  have hd' := hg.coord he hd (e.map_target hy) (e.right_inv hy) hz'
  refine (hd'.comp (f:= e.symm ∘ f ∘ c) (hf.coord hc he hz rfl hy)).congr ?_
  filter_upwards [((hf.continuousAt.comp (c.continuousAt hz))).eventually
    (e.open_target.mem_nhds hy)] with w hw
  exact congrArg (d.symm ∘ g) (e.right_inv hw)

lemma HolAt.comp_of_eq {y : Y} (hg : HolAt g y) (hf : HolAt f x) (h : f x = y) :
    HolAt (g ∘ f) x := by subst y; exact hg.comp hf

lemma HolOn.continuousOn (hf : HolOn f s) : ContinuousOn f s :=
  fun x hx ↦ (hf x hx).continuousAt.continuousWithinAt

lemma HolOn.mono (hf : HolOn f s) (h : t ⊆ s) : HolOn f t := fun x hx ↦ hf x (h hx)

lemma HolOn.comp {u : Set Y} (hg : HolOn g u) (hf : HolOn f s) (h : MapsTo f s u) :
    HolOn (g ∘ f) s := fun x hx ↦ (hg _ (h hx)).comp (hf x hx)

/-- Open partial homeomorphism, holomorphic both ways. -/
structure Patch (X Y : Type) [TopologicalSpace X] [TopologicalSpace Y]
    [Surface X] [Surface Y] where
  toOpen : OpenPartialHomeomorph X Y
  hol' : HolOn toOpen toOpen.source
  symm_hol' : HolOn toOpen.symm toOpen.target

abbrev Chart (X : Type) [TopologicalSpace X] [Surface X] := Patch ℂ X

namespace Patch

variable (p : Patch X Y)

def source : Set X := p.toOpen.source
def target : Set Y := p.toOpen.target

@[coe] def toFun : X → Y := p.toOpen
instance : CoeFun (Patch X Y) (fun _ ↦ X → Y) := ⟨toFun⟩

lemma hol : HolOn p p.source := p.hol'
lemma holAt (hx : x ∈ p.source) : HolAt p x := p.hol x hx

@[symm] protected def symm : Patch Y X := ⟨p.toOpen.symm, p.symm_hol', p.hol'⟩

@[simp] lemma symm_symm : p.symm.symm = p := rfl
@[simp] lemma symm_source : p.symm.source = p.target := rfl
@[simp] lemma symm_target : p.symm.target = p.source := rfl

@[simp] lemma source_toOpen : p.toOpen.source = p.source := rfl
@[simp] lemma target_toOpen : p.toOpen.target = p.target := rfl
@[simp] lemma coe_toOpen : (p.toOpen : X → Y) = p := rfl
@[simp] lemma coe_toOpen_symm : (p.toOpen.symm : Y → X) = p.symm := rfl

@[simp] lemma map_source (hx : x ∈ p.source) : p x ∈ p.target := p.toOpen.map_source hx
@[simp] lemma map_target {y : Y} (hy : y ∈ p.target) : p.symm y ∈ p.source := p.symm.map_source hy
@[simp] lemma left_inv (hx : x ∈ p.source) : p.symm (p x) = x := p.toOpen.left_inv hx
@[simp] lemma right_inv {y : Y} (hy : y ∈ p.target) : p (p.symm y) = y := p.toOpen.right_inv hy

lemma open_source : IsOpen p.source := p.toOpen.open_source
lemma open_target : IsOpen p.target := p.symm.open_source
lemma source_mem_nhds (hx : x ∈ p.source) : p.source ∈ 𝓝 x := p.open_source.mem_nhds hx
lemma target_mem_nhds {y : Y} (hy : y ∈ p.target) : p.target ∈ 𝓝 y := p.open_target.mem_nhds hy

protected lemma mapsTo : MapsTo p p.source p.target := fun _ ↦ p.map_source
protected lemma injOn : InjOn p p.source := p.toOpen.injOn
protected lemma bijOn : BijOn p p.source p.target := p.toOpen.bijOn
lemma image_source : p '' p.source = p.target := p.bijOn.image_eq

@[fun_prop]
protected lemma continuousOn : ContinuousOn p p.source := p.hol.continuousOn
@[fun_prop]
protected lemma continuousAt (hx : x ∈ p.source) : ContinuousAt p x := (p.hol x hx).continuousAt

lemma isOpen_image (hs : IsOpen s) (h : s ⊆ p.source) : IsOpen (p '' s) :=
  p.toOpen.isOpen_image_of_subset_source hs h

lemma map_nhds_eq (hx : x ∈ p.source) : map p (𝓝 x) = 𝓝 (p x) :=
  p.toOpen.map_nhds_eq hx

lemma image_mem_nhds (hx : x ∈ p.source) (hs : s ∈ 𝓝 x) : p '' s ∈ 𝓝 (p x) :=
  p.map_nhds_eq hx ▸ image_mem_map hs

lemma left_eventually (hx : x ∈ p.source) : p.symm ∘ p =ᶠ[𝓝 x] id :=
  (eventually_mem_set.mpr (p.source_mem_nhds hx)).mono fun _ ↦ p.left_inv
lemma right_eventually {y : Y} (hy : y ∈ p.target) : p ∘ p.symm =ᶠ[𝓝 y] id := p.symm.left_eventually hy

variable (X) in
def refl : Patch X X :=
  ⟨.refl X, fun _ _ ↦ holAt_id, fun _ _ ↦ holAt_id⟩

@[simp] lemma coe_refl : (refl X : X → X) = id := rfl
@[simp] lemma refl_source : (refl X).source = univ := rfl
@[simp] lemma refl_target : (refl X).target = univ := rfl
@[simp] lemma refl_symm : (refl X).symm = refl X := rfl

section
variable (q : Patch Y Z)
protected def trans : Patch X Z :=
  ⟨p.toOpen.trans q.toOpen,
    fun _ hx ↦ (q.hol _ hx.2).comp (p.hol _ hx.1),
    fun _ hz ↦ (p.symm.hol _ hz.2).comp (q.symm.hol _ hz.1)⟩
@[simp] lemma coe_trans : (p.trans q : X → Z) = q ∘ p := rfl
@[simp] lemma trans_symm : (p.trans q).symm = q.symm.trans p.symm := rfl
@[simp] lemma trans_source : (p.trans q).source = p.source ∩ p ⁻¹' q.source := rfl
@[simp] lemma trans_target : (p.trans q).target = q.target ∩ q.symm ⁻¹' p.target := rfl
end

section
variable (s)
def restr : Patch X Y :=
  ⟨p.toOpen.restr s,
    fun _ hx ↦ p.hol _ hx.1, fun _ hy ↦ p.symm.hol _ hy.1⟩

@[simp] lemma coe_restr : (p.restr s : X → Y) = p := rfl
@[simp] lemma coe_restr_symm : ((p.restr s).symm : Y → X) = p.symm := rfl
@[simp] lemma restr_source : (p.restr s).source = p.source ∩ interior s := rfl
@[simp] lemma restr_target : (p.restr s).target = p.target ∩ p.symm ⁻¹' interior s := rfl
end

end Patch

def Surface.patch {c : OpenPartialHomeomorph ℂ X} (hc : c ∈ Surface.atlas) : Chart X :=
  ⟨c, fun _ hz ↦ ⟨c.continuousAt hz, by
    rintro _ rfl d hd z _ rfl
    exact Surface.compat hc hd hz⟩,
    fun _ hx ↦ ⟨c.symm.continuousAt hx, by
      rintro d hd _ rfl z hz rfl _
      exact Surface.compat hd hc hz hx⟩⟩

lemma exists_chart (x : X) : ∃ p : Chart X, x ∈ p.target := by
  obtain ⟨_,hc,hx⟩ := Surface.cover x
  exact ⟨Surface.patch hc, hx⟩

lemma holAt_comp_patch_iff {W : Type} [TopologicalSpace W] [Surface W]
    (p : Patch W X) {w : W} (hw : w ∈ p.source) :
    HolAt (f ∘ p) w ↔ HolAt f (p w) := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.comp (p.holAt hw)⟩
  refine (h.comp_of_eq (p.symm.holAt (p.map_source hw)) (p.left_inv hw)).congr ?_
  exact (p.right_eventually (p.map_source hw)).mono fun _ he ↦ congrArg f he

lemma holAt_patch_comp_iff (p : Patch Y Z) (hx : ∀ᶠ t in 𝓝 x, f t ∈ p.source) :
    HolAt (p ∘ f) x ↔ HolAt f x := by
  refine ⟨fun h ↦ ?_, (p.holAt hx.self_of_nhds).comp⟩
  exact ((p.symm.holAt (p.map_source hx.self_of_nhds)).comp (f:=p ∘ f) h).congr
    (hx.mono fun _ ht ↦ p.left_inv ht)

lemma holAt_chart {f : X → ℂ} (c : Chart X) {z : ℂ} (hz : z ∈ c.source) :
    HolAt f (c z) ↔ AnalyticAt ℂ (f ∘ c) z :=
  (holAt_comp_patch_iff c hz).symm.trans holAt_complex

lemma holAt_chart_symm {f : X → ℂ} (c : Chart X) (hx : x ∈ c.target) :
    HolAt f x ↔ AnalyticAt ℂ (f ∘ c) (c.symm x) :=
  by rw [← holAt_chart c (c.map_target hx), c.right_inv hx]

lemma HolAt.eventually (h : HolAt f x) : ∀ᶠ y in 𝓝 x, HolAt f y := by
  obtain ⟨c,hc⟩ := exists_chart x
  obtain ⟨d,hd⟩ := exists_chart (f x)
  have ha := (holAt_chart_symm c hc).mp ((d.symm.holAt hd).comp h)
  have hu : ∀ᶠ t in 𝓝 x, f t ∈ d.symm.source :=
    h.continuousAt.eventually (d.target_mem_nhds hd)
  filter_upwards [c.target_mem_nhds hc,
    (c.symm.continuousAt hc).eventually ha.eventually_analyticAt, hu.eventually_nhds] with y hy h₁ h₂
  exact (holAt_patch_comp_iff d.symm h₂).mp ((holAt_chart_symm c hy).mpr h₁)

lemma isOpen_holAt : IsOpen {x | HolAt f x} := isOpen_iff_mem_nhds.mpr fun _ hx ↦ HolAt.eventually hx

lemma HolOn.congr {f' : X → Y} (hf : HolOn f s) (hs : IsOpen s) (h : EqOn f' f s) :
    HolOn f' s := fun x hx ↦ (hf x hx).congr (h.symm.eventuallyEq_of_mem (hs.mem_nhds hx))

/-- Biholomorphic locally (map given globally, but property only of the germ). -/
def ÉtAt (f : X → Y) (x : X) : Prop := ∃ p : Patch X Y, x ∈ p.source ∧ ⇑p = f

def ÉtOn (f : X → Y) (s : Set X) := ∀ x ∈ s, ÉtAt f x

lemma Patch.étAt (p : Patch X Y) (hx : x ∈ p.source) : ÉtAt p x := ⟨p,hx,rfl⟩

lemma ÉtAt.holAt (h : ÉtAt f x) : HolAt f x := by
  obtain ⟨_,hx,rfl⟩ := h
  exact Patch.holAt _ hx

lemma ÉtAt.continuousAt (h : ÉtAt f x) : ContinuousAt f x := h.holAt.continuousAt

lemma ÉtAt.eventually (h : ÉtAt f x) : ∀ᶠ y in 𝓝 x, ÉtAt f y := by
  obtain ⟨p,hx,rfl⟩ := h
  filter_upwards [p.source_mem_nhds hx] with y hy using p.étAt hy

lemma ÉtAt.map_nhds_eq (h : ÉtAt f x) : map f (𝓝 x) = 𝓝 (f x) := by
  obtain ⟨_,hx,rfl⟩ := h
  exact Patch.map_nhds_eq _ hx

lemma ÉtAt.comp (hg : ÉtAt g (f x)) (hf : ÉtAt f x) : ÉtAt (g ∘ f) x := by
  obtain ⟨p,hx,rfl⟩ := hf
  obtain ⟨q,hy,rfl⟩ := hg
  exact (p.trans q).étAt ⟨hx,hy⟩
lemma ÉtAt.comp_of_eq {y : Y} (hg : ÉtAt g y) (hf : ÉtAt f x) (h : f x = y) :
    ÉtAt (g ∘ f) x := by subst y; exact hg.comp hf

@[simp] lemma étAt_id : ÉtAt id x := (Patch.refl X).étAt trivial

def Patch.mkMaps (f : X → Y) (g : Y → X) (s : Set X) (t : Set Y)
    (hs : IsOpen s) (ht : IsOpen t)
    (hf : HolOn f s) (hg : HolOn g t)
    (hm : MapsTo f s t) (hn : MapsTo g t s)
    (h : InvOn g f s t) : Patch X Y where
  toOpen := {
    toFun := f, invFun := g
    source := s, target := t
    open_source := hs, open_target := ht
    map_source' := hm, map_target' := hn
    left_inv' := h.1, right_inv' := h.2
    continuousOn_toFun := hf.continuousOn
    continuousOn_invFun := hg.continuousOn }
  hol' := hf
  symm_hol' := hg

def Patch.replace (p : Patch X Y) {f : X → Y} (h : EqOn f p p.source) : Patch X Y :=
  Patch.mkMaps f p.symm p.source p.target p.open_source p.open_target
    (p.hol.congr p.open_source h) p.symm.hol
    (fun _ hx ↦ by rw [h hx]; exact p.map_source hx) p.symm.mapsTo
    ⟨fun _ hx ↦ by rw [h hx]; exact p.left_inv hx,
     fun _ hy ↦ (h (p.map_target hy)).trans (p.right_inv hy)⟩

lemma ÉtAt.congr {f' : X → Y} (hf : ÉtAt f x) (h : f =ᶠ[𝓝 x] f') : ÉtAt f' x := by
  obtain ⟨p,hx,rfl⟩ := hf
  let s := {z | f' z = p z}
  have hs : x ∈ interior s := mem_interior_iff_mem_nhds.mpr h.symm
  have he : EqOn f' (p.restr s) (p.restr s).source := fun _ hz ↦ show _ ∈ s from interior_subset hz.2
  exact ((p.restr s).replace he).étAt ⟨hx,hs⟩

lemma ÉtAt.left_inverse {g : Y → X} (hf : ÉtAt f x) (h : g ∘ f =ᶠ[𝓝 x] id) :
    ÉtAt g (f x) := by
  obtain ⟨p,hx,rfl⟩ := hf
  refine (p.symm.étAt (p.map_source hx)).congr ?_
  rw [← p.map_nhds_eq hx, Filter.EventuallyEq, eventually_map]
  filter_upwards [h, p.source_mem_nhds hx] with z hz hq using (p.left_inv hq).trans hz.symm

lemma ÉtOn.holOn (hf : ÉtOn f s) : HolOn f s := fun x hx ↦ (hf x hx).holAt

lemma ÉtOn.isOpen_image (hf : ÉtOn f s) (hs : IsOpen s) : IsOpen (f '' s) := by
  refine isOpen_iff_mem_nhds.mpr ?_
  rintro _ ⟨x,hx,rfl⟩
  rw [← (hf _ hx).map_nhds_eq]
  exact image_mem_map (hs.mem_nhds hx)

lemma ÉtOn.mono (hf : ÉtOn f s) (h : t ⊆ s) : ÉtOn f t := fun x hx ↦ hf x (h hx)

lemma ÉtOn.comp {u : Set Y} (hg : ÉtOn g u) (hf : ÉtOn f s) (h : MapsTo f s u) :
    ÉtOn (g ∘ f) s := fun x hx ↦ (hg _ (h hx)).comp (hf x hx)

def ÉtOn.patch [Nonempty X] (hf : ÉtOn f s) (hs : IsOpen s) (hi : InjOn f s) : Patch X Y := by
  let g := Function.invFunOn f s
  have he : LeftInvOn g f s := hi.leftInvOn_invFunOn
  refine Patch.mkMaps f g s (f '' s) hs (hf.isOpen_image hs)
    hf.holOn ?_ (mapsTo_image ..) ?_ ⟨he, ?_⟩
  · rintro _ ⟨x,hx,rfl⟩
    exact ((hf _ hx).left_inverse (g:=g) ((eventually_mem_set.mpr (hs.mem_nhds hx)).mono fun _ h ↦ he h)).holAt
  · rintro _ ⟨x,hx,rfl⟩; rw [he hx]; exact hx
  · rintro _ ⟨x,hx,rfl⟩; rw [he hx]

section
variable [Nonempty X] (hf : ÉtOn f s) (hs : IsOpen s) (hi : InjOn f s)

@[simp] lemma ÉtOn.coe_patch : (hf.patch hs hi : X → Y) = f := rfl
@[simp] lemma ÉtOn.patch_source : (hf.patch hs hi).source = s := rfl
@[simp] lemma ÉtOn.patch_target : (hf.patch hs hi).target = f '' s := rfl
end


def LipAt {M N : Type*} [PseudoMetricSpace M] [PseudoMetricSpace N] (f : M → N) (x : M) : Prop :=
  ∃ K, ∃ s ∈ 𝓝 x, LipschitzOnWith K f s

/-- Chartwise locally Lipschitz at x. -/
def NiceAt {M : Type*} [PseudoMetricSpace M] (f : X → M) (x : X) : Prop :=
  ∀ (c : Chart X), x ∈ c.target → LipAt (f ∘ c) (c.symm x)

class GoodMetric (X : Type) [MetricSpace X] [Surface X] : Prop where
  to_chart (c : Chart X) : ∀ x ∈ c.target, LipAt c.symm x
  of_chart (c : Chart X) : ∀ z ∈ c.source, LipAt c z

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.RS
