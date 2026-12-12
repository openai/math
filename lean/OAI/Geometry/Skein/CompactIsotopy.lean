import OAI.Geometry.Skein.SeparatingCut.CollarStraightening

/-!
Ambient isotopies of four-manifolds can be localized near compact sets while fixing a prescribed
subset.
-/

/-! ## A separating closed 3-manifold in the oriented smooth ambient X -/

namespace OAI.Geometry.Skein.IsotopySupport

open scoped ContDiff _root_.Manifold _root_.Topology
open Function Set Filter Manifold.PartialDiffeomorph
noncomputable section

variable (X Y : Type*) [TopologicalSpace X] [ChartedSpace AmbientSpace X]
  [TopologicalSpace Y] [ChartedSpace (Euclidean 3) Y]

/-- The interval of available parallel cuts. -/
abbrev levels : Set ℝ := Ioo (-3 : ℝ) 3

abbrev collarCharts : ChartedSpace (ℝ × Euclidean 3) (ℝ × Y) := prodChartedSpace _ _ (Euclidean 3) _
attribute [local instance] collarCharts

structure Collar where
  height : X → ℝ
  smooth : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ height
  chart : Manifold.SmoothPartialEquiv (ℝ × Euclidean 3) AmbientSpace (ℝ × Y) X
  source : chart.source = levels ×ˢ univ
  target : chart.target = height ⁻¹' levels
  height_chart : ∀ p ∈ chart.source, height (chart p) = p.1

end

end OAI.Geometry.Skein.IsotopySupport

/-! ## Small smooth families on a compact manifold -/

namespace OAI.Geometry.Skein.IsotopySupport

open scoped ContDiff _root_.Manifold _root_.Topology
open Function Set Filter Manifold.PartialDiffeomorph
noncomputable section

variable {X : Type*} [TopologicalSpace X] [ChartedSpace AmbientSpace X]

abbrev SelfDiffeomorph (X : Type*) [TopologicalSpace X] [ChartedSpace AmbientSpace X] :=
  X ≃ₘ⟮𝓡 4, 𝓡 4⟯ X

abbrev identity : SelfDiffeomorph X := Diffeomorph.refl _ _ ∞

end

end OAI.Geometry.Skein.IsotopySupport

/-! A proof independent of any Morse position for isotopies of skeins. -/

namespace OAI.Geometry.Skein.IsotopySupport

open scoped ContDiff _root_.Manifold _root_.Topology
open Function Set Filter Manifold.PartialDiffeomorph
noncomputable section

universe u
variable {X : Type u} {Y : Type*}
variable [TopologicalSpace X] [ChartedSpace AmbientSpace X]
  [TopologicalSpace Y] [ChartedSpace (Euclidean 3) Y]
variable {f g k : SelfDiffeomorph X} (o : Manifold.ChartOrientation AmbientSpace X) (C : Collar X Y)

namespace SupportedIsotopy

def id : Isotopy (identity : SelfDiffeomorph X) where
  step _ := identity
  starts := rfl
  ends := rfl
  smooth := contMDiff_snd
  smooth_inv := contMDiff_snd

def mul (γ : Isotopy f) (η : Isotopy g) : Isotopy (f.trans g) where
  step u := (γ.step u).trans (η.step u)
  starts := by rw [γ.starts,η.starts]; simp
  ends := by rw [γ.ends,η.ends]
  smooth := η.smooth.comp (contMDiff_fst.prodMk γ.smooth)
  smooth_inv := γ.smooth_inv.comp (contMDiff_fst.prodMk η.smooth_inv)

def inv (γ : Isotopy f) : Isotopy f.symm where
  step u := (γ.step u).symm
  starts := by rw [γ.starts]; rfl
  ends := by rw [γ.ends]
  smooth := γ.smooth_inv
  smooth_inv := γ.smooth

def FixesOn (γ : Isotopy f) (S : Set X) := ∀ (u : ℝ) (x : X), x ∈ S → γ.step u x = x

lemma fixes {γ : Isotopy f} {S : Set X} (h : FixesOn γ S) {x : X} (hx : x ∈ S) : f x = x :=
  γ.ends ▸ h 1 x hx

lemma fixesOn_id (S : Set X) : FixesOn id S := fun _ _ _ => rfl

lemma fixesOn_mul {γ : Isotopy f} {η : Isotopy g} {S : Set X} (h : FixesOn γ S) (h' : FixesOn η S) :
    FixesOn (mul γ η) S := by
  intro t x hx
  change η.step t (γ.step t x) = x; rw [h t x hx, h' t x hx]

lemma fixesOn_inv {γ : Isotopy f} {S : Set X} (h : FixesOn γ S) : FixesOn (inv γ) S := fun u x hx =>
  (γ.step u).injective ((Diffeomorph.apply_symm_apply ..).trans (h u x hx).symm)

end SupportedIsotopy

end

end OAI.Geometry.Skein.IsotopySupport

/-! Compactly supported `Isotopy` on `AmbientSpace`-manifolds, and localization of motions. -/

namespace OAI.Geometry.Skein.CompactIsotopy

open scoped ContDiff _root_.Topology _root_.Manifold Function
open Function Set Filter Manifold.PartialDiffeomorph
noncomputable section

open SeparatingCut (TimeProductModel FamilyInverse eventually_between towards smoothInterpolate)
open IsotopySupport (SelfDiffeomorph)

universe u w v
variable {X : Type u} [TopologicalSpace X] [ChartedSpace AmbientSpace X]

/-- Travels via `Isotopy` supported in a *compact* subset of U (joint support). -/
def CompactlyIsotopic (f : SelfDiffeomorph X) (U : Set X) :=
  ∃ (K : Set X) (γ : Isotopy f), IsCompact K ∧ K ⊆ U ∧ IsotopySupport.SupportedIsotopy.FixesOn γ Kᶜ

variable {K J U V : Set X} {f g : SelfDiffeomorph X}
namespace CompactlyIsotopic

protected lemma mono (h : CompactlyIsotopic f U) (e : U ⊆ V) : CompactlyIsotopic f V := by
  obtain ⟨k, γ, u, m, r⟩ := h
  exact ⟨k, γ, u, m.trans e, r⟩

protected lemma id (U : Set X) : CompactlyIsotopic IsotopySupport.identity U :=
  ⟨∅, IsotopySupport.SupportedIsotopy.id, isCompact_empty, empty_subset _,
      IsotopySupport.SupportedIsotopy.fixesOn_id _⟩

protected lemma inv (h : CompactlyIsotopic f U) : CompactlyIsotopic f.symm U := by
  obtain ⟨k, γ, u, m, r⟩ := h
  exact ⟨k, IsotopySupport.SupportedIsotopy.inv γ, u, m, IsotopySupport.SupportedIsotopy.fixesOn_inv
      r⟩

protected lemma comp (h : CompactlyIsotopic f U) (e : CompactlyIsotopic g U) :
    CompactlyIsotopic (f.trans g) U := by
  obtain ⟨k, γ, u, m, r⟩ := h
  obtain ⟨j, η, v, w, q⟩ := e
  exact ⟨k ∪ j, IsotopySupport.SupportedIsotopy.mul γ η, u.union v, union_subset m w,
    IsotopySupport.SupportedIsotopy.fixesOn_mul
      (fun s x i => r s x (show _ from (compl_subset_compl.mpr (subset_union_left : k ⊆ k∪j)) i))
      (fun s x i => q s x (show _ from (compl_subset_compl.mpr (subset_union_right : j ⊆ k∪j)) i))⟩

lemma fixed (h : CompactlyIsotopic f U) {x : X} (e : x ∉ U) : f x = x := by
  obtain ⟨k, γ, _, m, r⟩ := h
  exact γ.ends ▸ r 1 x (show x ∉ k from mt (fun i => m i) e)

lemma fixedNear [T2Space X] (h : CompactlyIsotopic f U) {x : X} (e : x ∉ U) :
    (f : X→ X) =ᶠ[𝓝 x] _root_.id := by
  obtain ⟨k, γ, u, m, r⟩ := h
  filter_upwards [u.isClosed.isOpen_compl.mem_nhds (show x ∉ k from mt (fun i => m i) e)] with y d
  exact IsotopySupport.SupportedIsotopy.fixes r d

lemma within (h : CompactlyIsotopic f U) (w : U ⊆ J) {x : X} : f x ∈ J ↔ x ∈ J := by
  have a := h.mono w
  refine ⟨?_, ?_⟩
  · by_contra! h
    exact h.2 ((a.fixed h.2) ▸ h.1)
  by_contra! h
  exact h.2 ((show x = f x from (f.symm_apply_apply x).symm.trans (a.inv.fixed h.2)) ▸ h.1)

variable [IsManifold (𝓡 4) ∞ X]

lemma preserves_orientation (o : Manifold.ChartOrientation AmbientSpace X)
    (h : CompactlyIsotopic f U) :
    o.PreservesOrientation o f.toPartialDiffeomorph := by
  obtain ⟨k, γ, _⟩ := h; rw [←γ.ends]; exact SeparatingCut.positive_step o γ _

end CompactlyIsotopic

open SeparatingCut (smoothInterpolate_zero smoothInterpolate_one smoothInterpolate_smooth)

namespace SmallDeformation

variable {a b : ℝ × X → X}
    (h : ∀ s, FamilyInverse AmbientSpace a b s)
    (d : ∀ x, a (0, x) = x)

def path : Isotopy (h 1).diffeo where
  step s := (h s).diffeo
  starts := Diffeomorph.ext d
  ends := rfl
  smooth := fun x => (h x.1).smooth x.2
  smooth_inv := fun x => (h x.1).inverse_smooth x.2

variable [T2Space X] [IsManifold (𝓡 4) ∞ X]

lemma realize {t : ℝ} {K : Set X} {a : ℝ × X → X} (e : IsCompact K)
    (p : ∀ x : X, ∀ᶠ y in 𝓝 (t, x), ContMDiffAt (TimeProductModel AmbientSpace) (𝓡 4) ∞ a y)
    (i : ∀ x, a (t, x) = x) (r : ∀ u x, x ∉ K → a (u, x) = x) :
    ∀ᶠ z in 𝓝 t, ∃ (f : SelfDiffeomorph X) (γ : Isotopy f),
      IsotopySupport.SupportedIsotopy.FixesOn γ Kᶜ ∧
      ∀ s x, γ.step s x = a (smoothInterpolate t z s, x) := by
  have : LocallyCompactSpace X := ChartedSpace.locallyCompactSpace AmbientSpace X
  obtain ⟨b, c⟩ := FamilyInverse.supported e r p i
  filter_upwards [eventually_between c] with z l
  let g := FamilyInverse.changeTime (smoothInterpolate t z) a; let w := FamilyInverse.changeTime (smoothInterpolate t z) b
  have h (s) : FamilyInverse AmbientSpace g w s := (l _ (SeparatingCut.transition_mem _)).reparam
      (SeparatingCut.smoothInterpolate_smooth t z).contDiffAt
  exact ⟨_, path h (by intro x; simp [g, FamilyInverse.changeTime, i]), fun s x k => r _ x k, fun s x => rfl⟩

end SmallDeformation

open SeparatingCut (towards)
open OAI.Geometry.Manifold (exists_smooth_cutoff)
variable [T2Space X] [IsManifold (𝓡 4) ∞ X]

/-- Locally supported compact germ extension along a smooth family of charts. Similar to
`ChartFamily` but compact support inside a given open W. -/
structure ChartFamily {E : Type w} {M : Type v} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] (c : ℝ → Manifold.SmoothPartialEquiv E AmbientSpace M X)
      (V : Set M) : Prop where
  isOpen : IsOpen V
  subset_source t : V ⊆ (c t).source
  smooth (t : ℝ) (x) (_ : x ∈ V) :
    ContMDiffAt (TimeProductModel E) (𝓡 4) ∞ (fun p => c p.1 p.2) (t, x)

namespace ChartFamily
variable {E : Type w} {M : Type v} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] {c : ℝ → Manifold.SmoothPartialEquiv E AmbientSpace M X}
      {V K : Set M}

variable (v : ChartFamily c V)

def interpolate (c : ℝ → Manifold.SmoothPartialEquiv E AmbientSpace M X) (V : Set M) (t : ℝ)
    (ρ : X → ℝ) :
    ℝ × X → X := by
  classical exact fun p =>
    (if p.2 ∈ c t '' V then c (towards t p.1 (ρ p.2)) ((c t).symm p.2) else p.2)

include v
omit [T2Space X] [IsManifold (𝓡 4) ∞ X] in
lemma isOpen_image (t) : IsOpen (c t '' V) :=
  (c t).isOpen_image v.isOpen (v.subset_source t)

omit [T2Space X] [IsManifold (𝓡 4) ∞ X] in
lemma interpolate_eq_id (t : ℝ) (ρ : X → ℝ) {s x} (u : s = t ∨ ρ x = 0) :
    interpolate c V t ρ (s, x) = x := by
  classical
  unfold interpolate
  split
  · rename_i h
    rw [show towards t s (ρ x) = t from u.elim (by simp +contextual [towards])
        (by simp +contextual [towards]),
      (c t).apply_symm_apply]
    obtain ⟨y, h, rfl⟩ := h
    exact (c t).mem_target (v.subset_source _ h)
  · rfl

omit [T2Space X] [IsManifold (𝓡 4) ∞ X] in
lemma interpolate_smooth {t : ℝ} {ρ : X → ℝ}
    (r : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ ρ)
    (w : ∀ x ∉ (c t '' V), ∀ᶠ y in 𝓝 x, ρ y = 0) :
    ContMDiff (TimeProductModel AmbientSpace) (𝓡 4) ∞ (interpolate c V t ρ) := by
  intro p
  by_cases h : p.2 ∈ c t '' V
  · have g : (c t).symm p.2 ∈ V ∧ p.2 ∈ (c t).target := by
      obtain ⟨x, a, eq⟩ := h
      rw [← eq, (c t).symm_apply_apply (v.subset_source _ a)]
      exact ⟨a, (c t).mem_target (v.subset_source _ a)⟩
    let f : ℝ × X → ℝ := fun j => towards t j.1 (ρ j.2)
    have y : ContMDiff (TimeProductModel AmbientSpace) 𝓘(ℝ, ℝ) ∞ f :=
      contMDiff_const.add ((r.comp contMDiff_snd).mul (contMDiff_fst.sub contMDiff_const))
    have j := ((c t).symm.contMDiffAt g.2).comp p
      (contMDiff_snd (I := 𝓘(ℝ, ℝ))).contMDiffAt
    refine ((v.smooth _ _ g.1).comp₂ (x := p) (f := f) (g := _ ∘ Prod.snd)
        (y p) j).congr_of_eventuallyEq ?_
    filter_upwards [continuousAt_snd.eventually ((v.isOpen_image t).mem_nhds h)] with q a
    simp [interpolate, a, f]
  refine (contMDiff_snd.contMDiffAt (x := p)).congr_of_eventuallyEq ?_
  exact (continuousAt_snd.eventually (w _ h)).mono fun _ a =>
    v.interpolate_eq_id t _ (Or.inr a)

omit v

def IsotopicNear (c : ℝ → Manifold.SmoothPartialEquiv E AmbientSpace M X) (K : Set M) (W : Set X)
    (t s : ℝ) :=
  ∃ f : SelfDiffeomorph X, CompactlyIsotopic f W ∧ ∀ x ∈ K, f ∘ c t =ᶠ[𝓝 x] c s

variable {t s d : ℝ} {W : Set X}

omit [T2Space X] [IsManifold (𝓡 4) ∞ X] in
lemma IsotopicNear.symm (h : IsotopicNear c K W t s) : IsotopicNear c K W s t :=
  let ⟨m, h, f⟩ := h
  ⟨m.symm, h.inv, fun _ i => (f _ i).symm.mono fun _ a =>
    (congrArg m.symm a).trans (m.symm_apply_apply _)⟩

omit [T2Space X] [IsManifold (𝓡 4) ∞ X] in
lemma IsotopicNear.trans (h : IsotopicNear c K W t s) (e : IsotopicNear c K W s d) :
    IsotopicNear c K W t d :=
  let ⟨m, h, f⟩ := h
  let ⟨n, j, z⟩ := e
  ⟨m.trans n, h.comp j, fun _ i => ((f _ i).fun_comp n).trans (z _ i)⟩

variable [SigmaCompactSpace X] (k : IsCompact K) (e : K ⊆ V) (u : ∀ t, c t '' K ⊆ W) (ho : IsOpen W)
include v k e ho

lemma eventually_isotopicNear (t : ℝ) (u : c t '' K ⊆ W) :
    ∀ᶠ s in 𝓝 t, IsotopicNear c K W t s := by
  let P := c t '' K
  have p : IsCompact P :=
    k.image_of_continuousOn ((c t).continuousOn.mono (e.trans (v.subset_source _)))
  have : LocallyCompactSpace X := ChartedSpace.locallyCompactSpace AmbientSpace X
  obtain ⟨J, hJ, a, b⟩ := exists_compact_between p (ho.inter (v.isOpen_image t))
    (subset_inter u (show P ⊆ _ from image_mono e))
  obtain ⟨ρ, r, _, w, f⟩ :=
    Manifold.exists_smooth_cutoff (𝓡 4) isOpen_interior.isClosed_compl p.isClosed
    (Set.disjoint_right.mpr fun _ j g => g (a j))
  have hb (x : X) (g : x ∉ c t '' V) : ∀ᶠ y in 𝓝 x, ρ y = 0 :=
    w x (fun j => g ((b (interior_subset j)).2))
  filter_upwards [SmallDeformation.realize (t := t) (a := interpolate c V t ρ) hJ
    (fun _ => Eventually.of_forall (v.interpolate_smooth r hb))
    (fun _ => v.interpolate_eq_id t _ (Or.inl rfl)) (fun _ x m => v.interpolate_eq_id t _ (Or.inr <|
      (w x (fun u => m (interior_subset u))).self_of_nhds))] with s l
  obtain ⟨L, γ, g, h⟩ := l
  refine ⟨L, ⟨J, γ, hJ, b.trans inter_subset_left, g⟩, fun x hx => ?_⟩
  filter_upwards [(c t).continuousAt (v.subset_source t (e hx)) |>.eventually
    (f _ (Set.mem_image_of_mem _ hx)), v.isOpen.mem_nhds (e hx)] with y l q
  rw [← γ.ends]
  simp only [comp_apply, h, SeparatingCut.smoothInterpolate_one, interpolate,
     ite_eq_left (mem_image_of_mem _ q), l, towards, (c t).symm_apply_apply (v.subset_source t q), one_mul, add_sub_cancel]

include u in
lemma isotopicNear (t s) : IsotopicNear c K W t s := by
  let H := {x | IsotopicNear c K W t x}
  have z (t) := v.eventually_isotopicNear k e ho t (u t)
  have l : IsOpen H := isOpen_iff_mem_nhds.mpr fun x h =>
    (z x).mono fun _ r => IsotopicNear.trans h r
  have j : IsOpen Hᶜ := isOpen_iff_mem_nhds.mpr fun x h =>
    (z x).mono fun _ r g => h (IsotopicNear.trans g r.symm)
  have a : IsClopen H := ⟨isOpen_compl_iff.mp j, l⟩
  exact (Set.mem_of_subset_of_mem (a.eq_univ ⟨t, (z t).self_of_nhds⟩).ge trivial : s ∈ H)

end ChartFamily

end

end OAI.Geometry.Skein.CompactIsotopy

namespace OAI.Geometry.Skein.CompactIsotopy

open scoped ContDiff _root_.Topology _root_.Manifold Function
open Set Filter Function Manifold.PartialDiffeomorph

/-! ## Travel paths relative to stationary ends -/
noncomputable section
section

universe u
variable {X : Type u} [TopologicalSpace X] [ChartedSpace AmbientSpace X]
open SeparatingCut (TimeProductModel FamilyInverse eventually_between towards smoothInterpolate)
open IsotopySupport (SelfDiffeomorph)

variable {V W S T K : Set X} {f g : SelfDiffeomorph X}

/-- Travel supported in compact subset U at all times and preserves S pointwise. -/
def RelIsotopic (f : SelfDiffeomorph X) (U S : Set X) :=
  ∃ (J : Set X) (γ : Isotopy f), IsCompact J ∧ J ⊆ U ∧ IsotopySupport.SupportedIsotopy.FixesOn γ
    Jᶜ ∧
    IsotopySupport.SupportedIsotopy.FixesOn γ S

namespace RelIsotopic

lemma compactlyIsotopic (h : RelIsotopic f V S) : CompactlyIsotopic f V := by
  obtain ⟨J, γ, v, w, d, _⟩ := h
  exact ⟨J, γ, v, w, d⟩

lemma fixed (h : RelIsotopic f V S) {x : X} (hx : x ∈ S) : f x = x := by
  obtain ⟨J, γ, v, w, d, e⟩ := h
  exact γ.ends ▸ e 1 x hx

lemma trans (h : RelIsotopic f V S) (k : RelIsotopic g V S) : RelIsotopic (f.trans g) V S := by
  obtain ⟨i, γ, r, s, d, e⟩ := h
  obtain ⟨j, η, u, v, a, b⟩ := k
  exact ⟨i ∪ j, IsotopySupport.SupportedIsotopy.mul γ η, r.union u, union_subset s v,
    IsotopySupport.SupportedIsotopy.fixesOn_mul
      (fun t x hx => d t x ((compl_subset_compl.mpr (subset_union_left : i ⊆ i∪j)) hx))
      (fun t x hx => a t x ((compl_subset_compl.mpr (subset_union_right : j ⊆ i∪j)) hx)),
    IsotopySupport.SupportedIsotopy.fixesOn_mul e b⟩

lemma symm (h : RelIsotopic f V S) : RelIsotopic f.symm V S := by
  obtain ⟨J, γ, a, b, c, r⟩ := h
  exact ⟨J, IsotopySupport.SupportedIsotopy.inv γ, a, b, IsotopySupport.SupportedIsotopy.fixesOn_inv
      c, IsotopySupport.SupportedIsotopy.fixesOn_inv r⟩

end RelIsotopic

namespace ChartFamily
variable {f : SelfDiffeomorph X} (γ : Isotopy f)

private def RelIsotopicNear (t s : ℝ) : Prop :=
  ∃ g : SelfDiffeomorph X, RelIsotopic g W S ∧ ∀ x ∈ K, g ∘ γ.step t =ᶠ[𝓝 x] γ.step s

private lemma relIsotopicNear_symm {t s} (h : RelIsotopicNear (W := W) (S := S) (K := K) γ t s) :
    RelIsotopicNear (W := W) (S := S) (K := K) γ s t :=
  let ⟨g, h, f⟩ := h
  ⟨g.symm, h.symm, fun _ i => (f _ i).symm.mono fun _ a =>
    (congrArg g.symm a).trans (g.symm_apply_apply _)⟩

private lemma relIsotopicNear_trans {t s d}
    (h : RelIsotopicNear (W := W) (S := S) (K := K) γ t s)
    (k : RelIsotopicNear (W := W) (S := S) (K := K) γ s d) :
    RelIsotopicNear (W := W) (S := S) (K := K) γ t d := by
  obtain ⟨m, h, b⟩ := h; obtain ⟨n, j, z⟩ := k
  exact ⟨m.trans n, h.trans j, fun _ i => ((b _ i).fun_comp n).trans (z _ i)⟩

private lemma eventually_relIsotopicNear [T2Space X] [IsManifold (𝓡 4) ∞ X] [SigmaCompactSpace X]
    (u : IsCompact K) (ho : IsOpen W) (t : ℝ) (l : γ.step t '' K ⊆ W)
    (station : IsotopySupport.SupportedIsotopy.FixesOn γ S) :
    ∀ᶠ s in 𝓝 t, RelIsotopicNear (W := W) (S := S) (K := K) γ t s := by
  let c := fun t => (γ.step t).toPartialDiffeomorph
  have v : ChartFamily c univ :=
    ⟨isOpen_univ, fun _ _ _ => trivial, fun _ _ _ => γ.smooth.contMDiffAt⟩
  have e : K ⊆ (univ : Set X) := subset_univ _
  let P := c t '' K
  have p : IsCompact P := u.image (γ.step t).contMDiff.continuous
  have : LocallyCompactSpace X := ChartedSpace.locallyCompactSpace AmbientSpace X
  obtain ⟨J, hJ, a, b⟩ := exists_compact_between p (ho.inter (v.isOpen_image t))
    (subset_inter l (show c t '' K ⊆ _ from image_mono e))
  obtain ⟨ρ, r, _, w, y⟩ :=
    Manifold.exists_smooth_cutoff (𝓡 4) isOpen_interior.isClosed_compl p.isClosed
    (Set.disjoint_right.mpr fun _ j g => g (a j))
  have hb (x : X) (g : x ∉ c t '' univ) : ∀ᶠ y in 𝓝 x, ρ y = 0 :=
    w x (fun j => g ((b (interior_subset j)).2))
  filter_upwards [SmallDeformation.realize (t := t) (a := interpolate c univ t ρ) hJ
    (fun _ => Eventually.of_forall (v.interpolate_smooth r hb))
    (fun _ => v.interpolate_eq_id t _ (Or.inl rfl)) (fun _ x m => v.interpolate_eq_id t _ (Or.inr <|
      (w x (fun i => m (interior_subset i))).self_of_nhds))] with s h
  obtain ⟨L, θ, g, m⟩ := h
  refine ⟨L, ⟨J, θ, hJ, b.trans inter_subset_left, g, ?_⟩, ?_⟩
  · intro k x hx
    rw [m k x]
    unfold interpolate
    split
    · change γ.step _ ((γ.step t).symm x) = _
      rw [show (γ.step t).symm x = x from
        (γ.step t).injective (Eq.trans ((γ.step t).apply_symm_apply x) ((station t x hx).symm))]
      apply station _ x hx
    · rfl
  intro x hx
  filter_upwards [(c t).continuousAt (v.subset_source t (e hx)) |>.eventually
    (y _ (Set.mem_image_of_mem _ hx)), v.isOpen.mem_nhds (e hx)] with y l q
  rw [← θ.ends]
  change θ.step 1 (c t y) = c s y
  simp only [m, SeparatingCut.smoothInterpolate_one, interpolate,
    ite_eq_left (mem_image_of_mem _ q), l, towards, (c t).symm_apply_apply (v.subset_source t q), one_mul, add_sub_cancel]

private lemma relIsotopicNear [T2Space X] [IsManifold (𝓡 4) ∞ X] [SigmaCompactSpace X]
    (u : IsCompact K) (ho : IsOpen W)
    (tracks : ∀ t : ℝ, γ.step t '' K ⊆ W)
    (station : IsotopySupport.SupportedIsotopy.FixesOn γ S) (t s : ℝ) :
    RelIsotopicNear (W := W) (S := S) (K := K) γ t s := by
  let H := {x | RelIsotopicNear (W:=W) (S:=S) (K:=K) γ t x}
  have j r := eventually_relIsotopicNear γ u ho r (tracks r) station
  have z : IsOpen H :=
    isOpen_iff_mem_nhds.mpr fun x hx => (j x).mono fun _ r => relIsotopicNear_trans γ hx r
  have y : IsOpen Hᶜ := isOpen_iff_mem_nhds.mpr fun x hx =>
    (j x).mono fun _ r g => hx (relIsotopicNear_trans γ g (relIsotopicNear_symm γ r))
  have a : IsClopen H := ⟨isOpen_compl_iff.mp y, z⟩
  exact (Set.mem_of_subset_of_mem (a.eq_univ ⟨t, (j t).self_of_nhds⟩).ge (Set.mem_univ s) : s ∈ H)

end ChartFamily

theorem localized_rel [T2Space X] [IsManifold (𝓡 4) ∞ X] [SigmaCompactSpace X]
    (γ : Isotopy f) (e : IsCompact K) (h : IsOpen V)
    (v : ∀ t x, x ∈ K → γ.step t x ∈ V) (station : IsotopySupport.SupportedIsotopy.FixesOn γ S) :
    ∃ g, RelIsotopic g V S ∧ ∀ x ∈ K, (g : X→X) =ᶠ[𝓝 x] f := by
  have a := ChartFamily.relIsotopicNear γ e h (fun t _ y => by obtain ⟨_, hy, rfl⟩ := y; exact v t _ hy) station 0 1
  unfold ChartFamily.RelIsotopicNear at a
  rw [γ.starts, γ.ends] at a
  exact a

end

universe u
variable {X : Type u} [TopologicalSpace X] [T2Space X] [ChartedSpace AmbientSpace X]
  [IsManifold (𝓡 4) ∞ X] [SigmaCompactSpace X]
open SeparatingCut (TimeProductModel FamilyInverse eventually_between towards smoothInterpolate transition_mem)
open IsotopySupport (SelfDiffeomorph)

variable {V S K : Set X} {f : SelfDiffeomorph X}
section Window

private def clampTime (γ : Isotopy f) : Isotopy f where
  step u := γ.step (smoothInterpolate 0 1 u)
  starts := by rw [SeparatingCut.smoothInterpolate_zero,γ.starts]
  ends := by rw [SeparatingCut.smoothInterpolate_one,γ.ends]
  smooth := γ.smooth.comp (((SeparatingCut.smoothInterpolate_smooth 0 1).contMDiff.comp contMDiff_fst).prodMk contMDiff_snd)
  smooth_inv := γ.smooth_inv.comp (((SeparatingCut.smoothInterpolate_smooth 0 1).contMDiff.comp contMDiff_fst).prodMk contMDiff_snd)

lemma clampTime_mem (s : ℝ) : smoothInterpolate (0 : ℝ) 1 s ∈ Icc (0 : ℝ) 1 := by
  simpa [smoothInterpolate, towards] using transition_mem s

def TracksIn (γ : Isotopy f) (K V : Set X) : Prop := ∀ t ∈ Icc (0 : ℝ) 1, MapsTo (γ.step t) K V

def FixesOn (γ : Isotopy f) (S : Set X) : Prop := ∀ t ∈ Icc (0 : ℝ) 1, EqOn (γ.step t) id S

end Window

lemma localized_rel_window (γ : Isotopy f) (e : IsCompact K) (h : IsOpen V)
    (v : TracksIn γ K V) (station : FixesOn γ S) :
    ∃ g, RelIsotopic g V S ∧ ∀ x ∈ K, (g : X→X) =ᶠ[𝓝 x] f :=
  localized_rel (clampTime γ) e h
    (fun t _ hx => v _ (clampTime_mem t) hx)
    (fun t _ hx => station _ (clampTime_mem t) hx)

/-- Localize while preserving all tails `A \ K`. -/
lemma localized_rel_tails (γ : Isotopy f) (e : IsCompact K) (h : IsOpen V)
    (v : TracksIn γ K V) (A : Set X) (tail : A \ K ⊆ interior S) (station : FixesOn γ S) :
    ∃ g, RelIsotopic g V S ∧ ∀ x ∈ A∪K, (g : X→X) =ᶠ[𝓝 x] f := by
  obtain ⟨g, w, k⟩ := localized_rel_window γ e h v station
  refine ⟨g, w, ?_⟩
  intro x hx
  by_cases kc : x ∈ K
  · exact k x kc
  filter_upwards [isOpen_interior.mem_nhds
    (tail ⟨hx.resolve_right kc, kc⟩)] with y hy
  rw [w.fixed (interior_subset hy)]
  rw [← γ.ends]
  exact (station 1 (by norm_num) (interior_subset hy)).symm

end

end OAI.Geometry.Skein.CompactIsotopy

/-! ## Moving either the filling or the straightening between the tube and its arc chart -/

namespace OAI.Geometry.Skein.CompactIsotopy

open scoped ContDiff _root_.Topology _root_.Manifold Function
open Function Set Filter Manifold.PartialDiffeomorph
noncomputable section

open SeparatingCut (TimeProductModel FamilyInverse)
variable {M E N F : Type} [TopologicalSpace M] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [ChartedSpace E M]
    [TopologicalSpace N] [NormedAddCommGroup F] [NormedSpace ℝ F] [ChartedSpace F N]
    (c : Manifold.SmoothPartialEquiv E F M N) {U : Set M} (u : U ⊆ c.source)

namespace ChartTransport

variable {a b : ℝ × M→M} (A : ∀ s, FamilyInverse E a b s) (e : ∀ t x, x ∉ U → a (t, x) = x)
include A e
lemma supportedInv : ∀ t x, x ∉ U → b (t, x) = x := by
  intro t x q; have h := (A t).gf x; rwa [e t x q] at h
include u
lemma source (s) {x} : a (s, x) ∈ c.source ↔ x ∈ c.source := by
  by_cases q : x ∈ U
  · have h : x ∈ c.source := u q
    refine iff_of_true ?_ h
    by_contra hn
    have j : b (s, a (s, x)) = a (s, x) := supportedInv A e _ _ (mt (fun i => u i) hn)
    rw [(A s).gf] at j
    exact hn (j ▸ h)
  rw [e s x q]
omit A e u
variable (a) in
open Classical in
def carry (p : ℝ × N) : N :=
  if p.2 ∈ c.target then c (a (p.1, c.symm p.2)) else p.2

lemma carry_out {t x} (j : x ∉ c.target) : carry c a (t, x) = x := ite_eq_right j

lemma carry_in {t x} (j : x ∈ c.target) : carry c a (t, x) = c (a (t, c.symm x)) := ite_eq_left j

lemma carries {t x} (j : x ∈ c.source) : carry c a (t, c x) = c (a (t, x)) := by
  rw [carry_in _ (c.mem_target j), c.symm_apply_apply j]
include A e
include u
lemma inv (z x) : carry c b (z, carry c a (z, x)) = x := by
  by_cases p : x ∈ c.target
  · rw [carry_in _ p, carries _ ((source c u A e z).mpr (c.mem_source p)), (A z).gf,
        c.apply_symm_apply p]
  rw [carry_out _ p, carry_out _ p]

omit A u
lemma carry_off {t x} (v : x ∉ c '' U) : carry c a (t, x) = x := by
  by_cases h : x ∈ c.target
  · have m : c.symm x ∉ U := fun z => v ⟨_, z, c.apply_symm_apply h⟩
    rw [carry_in c h, e t _ m, c.apply_symm_apply h]
  exact carry_out _ h
include A u
variable [T2Space N]

theorem inverse_family (k : IsCompact U) (s : ℝ) : FamilyInverse F (carry c a) (carry c b) s := by
  have h (f g : ℝ × M→ M) (b : ∀ s, FamilyInverse E f g s) (l : ∀ s x, x ∉ U → f (s, x) = x)
      (x : N) :
      ContMDiffAt (TimeProductModel F) 𝓘(ℝ, F) ∞ (carry c f) (s, x) := by
    by_cases p : x ∈ c.target
    · apply ContMDiffAt.congr_of_eventuallyEq
        (f := fun z : ℝ × N => c (f (z.1, c.symm z.2)))
      · exact (c.contMDiffAt ((source c u b l s).mpr (c.mem_source p))).comp (s, x)
          (f := fun z : ℝ × N => f (z.1, c.symm z.2)) (((b s).smooth (c.symm x)).comp₂
          (x := (s, x)) (f := Prod.fst) (g := _ ∘ Prod.snd) (contMDiff_fst.contMDiffAt)
          ((c.symm.contMDiffAt p).comp _ contMDiff_snd.contMDiffAt))
      filter_upwards [continuousAt_snd (p := (s, x)) |>.eventually
          (c.open_target.mem_nhds p)] with z k
      exact carry_in _ k
    · have m : x∉ c '' U := by rintro ⟨_,i,rfl⟩; exact p (c.mem_target (u i))
      apply (contMDiff_snd.contMDiffAt (x := (s, x))).congr_of_eventuallyEq
      filter_upwards [continuousAt_snd (p := (s, x))
          ((k.image_of_continuousOn (c.continuousOn.mono u)).isClosed.isOpen_compl.mem_nhds
            m)] with z d
      exact carry_off c l d
  have l : ∀ s, FamilyInverse E b a s :=
    fun s => ⟨(A s).fg, (A s).gf, (A s).inverse_smooth, (A s).smooth⟩
  have z := supportedInv A e
  exact ⟨fun x => ChartTransport.inv c u A e s x, fun x => ChartTransport.inv c u l z s x,
      h a b A e, h b a l z⟩

end ChartTransport
open IsotopySupport (SelfDiffeomorph)

variable {M X : Type} [TopologicalSpace M] [ChartedSpace E M] [TopologicalSpace X]
  [ChartedSpace AmbientSpace X]
    [T2Space X] (c : Manifold.SmoothPartialEquiv E AmbientSpace M X) {U : Set M} (m : U ⊆ c.source)
    {a b : ℝ × M→ M} (A : ∀ s, FamilyInverse E a b s) (e : ∀ t x, x ∉ U → a (t, x) = x)
      (k : IsCompact U)
include m A e k
theorem exists_chart_isotopy (d : ∀ x, a (0, x) = x) : ∃ (f : SelfDiffeomorph X) (γ : Isotopy f),
    (∀ s x, γ.step s x = ChartTransport.carry c a (s, x)) ∧ IsotopySupport.SupportedIsotopy.FixesOn
      γ (c '' U)ᶜ :=
  ⟨_, SmallDeformation.path (ChartTransport.inverse_family c m A e k) (fun x => by
      by_cases h : x ∈ c.target
      · rw [ChartTransport.carry_in c h, d, c.apply_symm_apply h]
      exact ChartTransport.carry_out c h),
    fun _ _ => rfl, fun _ _ u => ChartTransport.carry_off c e u⟩

end

end OAI.Geometry.Skein.CompactIsotopy

/-!
## Shrinking the ball ports by diffeotopy

Take as small a thickened ball as needed for the support of the diffeotopy.
-/

namespace OAI.Geometry.Skein.IsotopySupport

open scoped ContDiff _root_.Manifold _root_.Topology Function
open Function Set Filter Manifold.PartialDiffeomorph Metric Real
noncomputable section

variable {X : Type*} [TopologicalSpace X] [ChartedSpace AmbientSpace X] [T2Space X]
  [IsManifold (𝓡 4) ∞ X]
variable {o : Manifold.ChartOrientation AmbientSpace X} (B : EmbeddedBall o)

omit [IsManifold (𝓡 4) ∞ X] [T2Space X] in
lemma exists_larger_ball {U : Set X} (hu : IsOpen U) (h : B.body ⊆ U) :
    ∃ ε : ℝ, 1 < ε ∧ closedBall (0 : AmbientSpace) ε ⊆ B.chart.source ∩ B.chart ⁻¹' U := by
  obtain ⟨ε, hε, ht⟩ := (isCompact_closedBall (0 : AmbientSpace) 1).exists_cthickening_subset_open
    (B.chart.isOpen_preimage_inter hu) fun x (hx : x ∈ closedDisk 4) => ⟨B.disk_subset_source hx, h ⟨x, hx, rfl⟩⟩
  rw [cthickening_closedBall hε.le zero_le_one] at ht
  exact ⟨ε+1, by linarith, ht⟩

end

end OAI.Geometry.Skein.IsotopySupport

/-! Take as small a thickened ball as needed for the support of the diffeotopy. -/

namespace OAI.Geometry.Skein.IsotopySupport

open scoped ContDiff _root_.Manifold _root_.Topology Function
open Function Set Filter Manifold.PartialDiffeomorph Metric Real
noncomputable section

variable {X : Type*} [TopologicalSpace X] [ChartedSpace AmbientSpace X] [T2Space X]
  [IsManifold (𝓡 4) ∞ X]
variable {o : Manifold.ChartOrientation AmbientSpace X} (B : EmbeddedBall o)

local notation "𝒯" => ModelWithCorners.prod 𝓘(ℝ,ℝ) (𝓡 4)

private theorem inside_scaled {a : ℝ} {x : AmbientSpace} {r : ℝ} (ha : a ∈ Icc 0 1)
    (hx : x ∈ closedBall 0 r) : a • x ∈ closedBall 0 r := by
  rw [mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_nonneg ha.1]
  exact le_trans (mul_le_of_le_one_left (norm_nonneg _) ha.2) (by simpa using hx)

/- An auxiliary ambient smooth family. -/
open Classical in
omit [IsManifold (𝓡 4) ∞ X] in
private theorem family_of_shrink {r : ℝ} (hr : 1 < r) (h : closedBall (0 : AmbientSpace) r ⊆
      B.chart.source) :
    ∃ G : ℝ × X → X,
      ContMDiff 𝒯 (𝓡 4) ∞ G ∧
      (∀ x, G (0, x) = x) ∧
      (∀ t x, x ∈ closedDisk 4 → G (t, B.chart x) = B.chart ((1 - Real.smoothTransition t) • x)) ∧
      (∀ t x, x ∉ B.chart '' closedBall (0 : AmbientSpace) r → G (t, x) = x) := by
  let D := closedBall (0 : AmbientSpace) r
  let W := B.chart '' D
  let f : ContDiffBump (0 : AmbientSpace) := ⟨1, r, zero_lt_one, hr⟩
  let d : ℝ → AmbientSpace → AmbientSpace := fun t x => (1 - Real.smoothTransition t * f x) • x
  let F : ℝ × X → AmbientSpace := fun p => d p.1 (B.chart.symm p.2)
  let G : ℝ × X → X := fun p => if p.2 ∈ B.chart.target then B.chart (F p) else p.2
  have hD (t : ℝ) (x : AmbientSpace) (hx : x ∈ D) : d t x ∈ D := inside_scaled
    ⟨sub_nonneg.mpr (le_trans (mul_le_of_le_one_right (smoothTransition.nonneg _) f.le_one)
      (smoothTransition.le_one _)), sub_le_self _ (mul_nonneg (smoothTransition.nonneg _) f.nonneg)⟩ hx
  have hE (t : ℝ) (x : AmbientSpace) (hx : x ∉ D) : d t x = x := by
    have he := f.zero_of_le_dist (x := x) (le_of_lt (lt_of_not_ge hx))
    simp [d, he]
  have hc : IsClosed W := ((isCompact_closedBall _ _).image_of_continuousOn
    ((continuousOn B.chart).mono h)).isClosed
  have hk (t : ℝ) (x : X) (hx : x ∉ W) : G (t, x) = x := by
    dsimp only [G, F]
    split_ifs with h1
    · rw [hE, B.chart.apply_symm_apply h1]
      exact fun he => hx ⟨_, he, B.chart.apply_symm_apply h1⟩
    rfl
  refine ⟨G, ?_, ?_, fun t x hx => ?_, hk⟩
  · rintro ⟨t, x⟩
    by_cases hx : x ∈ B.chart.target
    · have hm : F (t, x) ∈ B.chart.source := by
        by_cases hk : B.chart.symm x ∈ D
        · exact h (hD t _ hk)
        unfold F; rw [hE t _ hk]; exact B.chart.mem_source hx
      have hb : ContMDiffAt 𝒯 (𝓡 4) ∞ (fun p : ℝ × X => B.chart.symm p.2) (t, x) :=
        (B.chart.symm.contMDiffAt hx).comp _ contMDiffAt_snd
      have hf : ContMDiffAt 𝒯 (𝓡 4) ∞ F (t, x) := ((contMDiffAt_const.sub
        ((Real.smoothTransition.contDiff.contMDiff.comp contMDiff_fst).contMDiffAt.mul
          (f.contDiffAt.contMDiffAt.comp (t, x) hb))).smul hb)
      apply ((B.chart.contMDiffAt hm).comp (t, x) hf).congr_of_eventuallyEq
      filter_upwards [continuous_snd.continuousAt (x := (t, x)) (B.chart.open_target.mem_nhds hx)]
        with z hz using ite_eq_left hz
    have he : x ∉ W := fun ⟨y, hy, e⟩ => hx (e ▸ B.chart.mem_target (h hy))
    apply contMDiffAt_snd.congr_of_eventuallyEq (I := 𝒯)
    filter_upwards [continuous_snd.continuousAt (x := (t, x)) (hc.isOpen_compl.mem_nhds he)] with z
      hz
    exact hk z.1 z.2 hz
  · intro x; dsimp only [G, F, d]; split_ifs with hx
    · simp only [smoothTransition.zero, zero_mul, sub_zero, one_smul]; exact B.chart.apply_symm_apply hx
    rfl
  dsimp only [G, F]
  rw [ite_eq_left (B.chart.mem_target (B.disk_subset_source hx)), B.chart.symm_apply_apply
      (B.disk_subset_source hx)]
  simp [d, f.one_of_mem_closedBall hx]

open CompactIsotopy

theorem shrink_ball {U V : Set X} (hu : IsOpen U) (h : B.body ⊆ U)
    (hv : V ∈ 𝓝 (EmbeddedBall.center o B)) :
    ∃ (f : SelfDiffeomorph X), CompactlyIsotopic f U ∧ f '' B.body ⊆ V ∩ B.body := by
  obtain ⟨r, hr, hU⟩ := exists_larger_ball B hu h
  obtain ⟨G, hG, h0, hS, hF⟩ := family_of_shrink B hr (hU.trans inter_subset_left)
  have hγ := SmallDeformation.realize (K := B.chart '' closedBall (0 : AmbientSpace) r)
    ((isCompact_closedBall _ _).image_of_continuousOn ((continuousOn B.chart).mono (hU.trans inter_subset_left))) (fun _ => Eventually.of_forall hG) h0 hF
  obtain ⟨u, hp, hu', γ'⟩ :
      ∃ u : ℝ, 0 < u ∧ u < 1 ∧ ∃ (f : SelfDiffeomorph X) (γ : Isotopy f), CompactlyIsotopic f U ∧
      ∀ (t : ℝ) (x : X), γ.step t x = G (Real.smoothTransition t * u, x) := by
    obtain ⟨u, h₁, h₂, h₃⟩ := ((Filter.Eventually.and
      (hγ.filter_mono (nhdsWithin_le_nhds (s := Ioi 0)))
      (Ioo_mem_nhdsGT zero_lt_one))).exists
    obtain ⟨f, γ, e, k⟩ := h₁
    refine ⟨u, h₂, h₃, f, γ, ⟨_, γ, (isCompact_closedBall _ _).image_of_continuousOn
          ((continuousOn B.chart).mono (hU.trans inter_subset_left)), Set.image_subset_iff.mpr
          (hU.trans inter_subset_right), e⟩, fun t x => ?_⟩
    simpa only [SeparatingCut.smoothInterpolate, SeparatingCut.towards, zero_add,
        sub_zero] using k t x
  obtain ⟨f, γ, Hr, e⟩ := γ'
  let a : ℝ := 1 - Real.smoothTransition u
  have ha : 0 ≤ a := sub_nonneg.mpr (smoothTransition.le_one _)
  have hk : a < 1 := sub_lt_self _ (smoothTransition.pos_of_pos hp)
  have he (x : AmbientSpace) (hx : x ∈ closedDisk 4) : f (B.chart x) = B.chart (a • x) := by
    rw [← γ.ends, e, smoothTransition.one, one_mul, hS u x hx]
  have pow (n : ℕ) : ∃ (f : SelfDiffeomorph X), CompactlyIsotopic f U ∧ ∀ x ∈ closedDisk 4,
      f (B.chart x) = B.chart ((a^n) • x) := by
    induction n with
    | zero => exact ⟨identity,CompactlyIsotopic.id _,fun x _ => by simp [identity]⟩
    | succ n ih =>
      obtain ⟨g, l, H⟩ := ih
      refine ⟨f.trans g, Hr.comp l, fun x hx => ?_⟩
      change g (f _) = _
      rw [he x hx, H _ (inside_scaled ⟨ha, hk.le⟩ hx), pow_succ, mul_smul]
  obtain ⟨δ, hδ, hV⟩ := Metric.mem_nhds_iff.mp
    ((B.chart.continuousAt (B.disk_subset_source (a := (0 : AmbientSpace)) (by simp [closedDisk]))) hv)
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hδ hk
  obtain ⟨g, hH, he⟩ := pow n
  refine ⟨g, hH, ?_⟩
  rintro x ⟨x, ⟨y, hy, rfl⟩, rfl⟩
  rw [he y hy]
  refine ⟨hV ?_, ⟨_, inside_scaled ⟨by positivity, pow_le_one₀ ha hk.le⟩ hy, rfl⟩⟩
  change a ^ n • y ∈ ball 0 δ
  rw [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg ha _)]
  exact lt_of_le_of_lt (mul_le_of_le_one_right (pow_nonneg ha _) (by simpa [closedDisk] using hy))
    hn

end

end OAI.Geometry.Skein.IsotopySupport
