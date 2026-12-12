import OAI.Geometry.Skein.SeparatingCut.AmbientIsotopy

/-!
A smooth path of charts induces a compactly supported ambient isotopy agreeing with the chart
transition near a prescribed compact set.
-/

namespace OAI.Geometry.Manifold.AmbientIsotopy

open scoped ContDiff _root_.Topology _root_.Manifold Function
open Function Set Filter OAI.Geometry.Manifold.PartialDiffeomorph
noncomputable section

open Skein.SeparatingCut (TimeProductModel FamilyInverse eventually_between towards smoothInterpolate)
open Skein.SeparatingCut (transition_mem smoothInterpolate_smooth)
universe u v w
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {X : Type u} [TopologicalSpace X] [ChartedSpace F X]
local notation "AutF" => (X ≃ₘ⟮𝓘(ℝ,F),𝓘(ℝ,F)⟯ X)
local notation "pid" => (Diffeomorph.refl (𝓘(ℝ,F)) X ∞)
structure SmoothFamily (f : AutF) where
  step : ℝ → AutF
  starts : step 0 = pid
  ends : step 1 = f
  smooth : ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, F))) 𝓘(ℝ, F) ∞ (fun x : ℝ × X => step x.1 x.2)
  smooth_inv : ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, F))) 𝓘(ℝ, F) ∞ (fun x : ℝ × X => (step x.1).symm x.2)

namespace Operations
variable {f g : X ≃ₘ⟮𝓘(ℝ, F), 𝓘(ℝ, F)⟯ X}

def mul (γ : AmbientIsotopy.SmoothFamily f) (η : AmbientIsotopy.SmoothFamily g) :
    AmbientIsotopy.SmoothFamily (f.trans g) where
  step u := (γ.step u).trans (η.step u)
  starts := by rw [γ.starts,η.starts]; simp
  ends := by rw [γ.ends,η.ends]
  smooth := η.smooth.comp (contMDiff_fst.prodMk γ.smooth)
  smooth_inv := γ.smooth_inv.comp (contMDiff_fst.prodMk η.smooth_inv)

def inv (γ : AmbientIsotopy.SmoothFamily f) : AmbientIsotopy.SmoothFamily f.symm where
  step u := (γ.step u).symm
  starts := by rw [γ.starts]; rfl
  ends := by rw [γ.ends]
  smooth := γ.smooth_inv
  smooth_inv := γ.smooth

def FixesOn (γ : AmbientIsotopy.SmoothFamily f) (S : Set X) :=
  ∀ (u : ℝ) (x : X), x ∈ S → γ.step u x = x

lemma fixesOn_mul {γ : AmbientIsotopy.SmoothFamily f} {η : AmbientIsotopy.SmoothFamily g}
    {S : Set X} (h : FixesOn γ S) (h' : FixesOn η S) :
    FixesOn (mul γ η) S := by
  intro t x hx
  change η.step t (γ.step t x) = x; rw [h t x hx, h' t x hx]

lemma fixesOn_inv {γ : AmbientIsotopy.SmoothFamily f} {S : Set X} (h : FixesOn γ S) :
    FixesOn (inv γ) S :=
  fun u x hx =>
  (γ.step u).injective ((Diffeomorph.apply_symm_apply ..).trans (h u x hx).symm)

end Operations

def CompactlyIsotopic (f : AutF) (U : Set X) :=
  ∃ (K : Set X) (γ : AmbientIsotopy.SmoothFamily f), IsCompact K ∧ K ⊆ U ∧ Operations.FixesOn γ Kᶜ

variable {K J U V : Set X} {f g : X ≃ₘ⟮𝓘(ℝ, F), 𝓘(ℝ, F)⟯ X}
namespace CompactlyIsotopic

protected lemma inv (h : CompactlyIsotopic f U) : CompactlyIsotopic f.symm U := by
  obtain ⟨k, γ, u, m, r⟩ := h
  exact ⟨k, Operations.inv γ, u, m, Operations.fixesOn_inv r⟩

protected lemma comp (h : CompactlyIsotopic f U) (e : CompactlyIsotopic g U) :
    CompactlyIsotopic (f.trans g) U := by
  obtain ⟨k, γ, u, m, r⟩ := h
  obtain ⟨j, η, v, w, q⟩ := e
  exact ⟨k ∪ j, Operations.mul γ η, u.union v, union_subset m w,
    Operations.fixesOn_mul
      (fun s x i => r s x (show _ from (compl_subset_compl.mpr (subset_union_left : k ⊆ k∪j)) i))
      (fun s x i => q s x (show _ from (compl_subset_compl.mpr (subset_union_right : j ⊆ k∪j)) i))⟩

end CompactlyIsotopic
open Skein.SeparatingCut (smoothInterpolate_zero smoothInterpolate_one smoothInterpolate_smooth)

namespace SmallDeformation

variable {a b : ℝ × X → X}
    (h : ∀ s, FamilyInverse F a b s)
    (d : ∀ x, a (0, x) = x)

def path : AmbientIsotopy.SmoothFamily (h 1).diffeo where
  step s := (h s).diffeo
  starts := Diffeomorph.ext d
  ends := rfl
  smooth := fun x => (h x.1).smooth x.2
  smooth_inv := fun x => (h x.1).inverse_smooth x.2

variable [T2Space X] [IsManifold 𝓘(ℝ, F) ∞ X]

lemma realize [FiniteDimensional ℝ F] {t : ℝ} {K : Set X} {a : ℝ × X → X} (e : IsCompact K)
    (p : ∀ x : X, ∀ᶠ y in 𝓝 (t, x), ContMDiffAt (TimeProductModel F) 𝓘(ℝ, F) ∞ a y)
    (i : ∀ x, a (t, x) = x) (r : ∀ u x, x ∉ K → a (u, x) = x) :
    ∀ᶠ z in 𝓝 t, ∃ (f : AutF) (γ : AmbientIsotopy.SmoothFamily f), Operations.FixesOn γ Kᶜ ∧
      ∀ s x, γ.step s x = a (smoothInterpolate t z s, x) := by
  have : LocallyCompactSpace X := ChartedSpace.locallyCompactSpace F X
  obtain ⟨b, c⟩ := FamilyInverse.supported e r p i
  filter_upwards [eventually_between c] with z l
  let g := FamilyInverse.changeTime (smoothInterpolate t z) a; let w := FamilyInverse.changeTime (smoothInterpolate t z) b
  have h (s) : FamilyInverse F g w s := (l _ (transition_mem _)).reparam
      (smoothInterpolate_smooth t z).contDiffAt
  exact ⟨_, path h (by intro x; simp [g, FamilyInverse.changeTime, i]), fun s x k => r _ x k, fun s x => rfl⟩

end SmallDeformation

variable [T2Space X] [IsManifold 𝓘(ℝ, F) ∞ X]

/-- Locally supported compact germ extension along a smooth family of charts. Similar to
`ChartFamily` but compact support inside a given open W. -/
structure ChartFamily {E : Type w} {M : Type v} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] (c : ℝ → SmoothPartialEquiv E F M X) (V : Set M) :
      Prop where
  isOpen : IsOpen V
  subset_source t : V ⊆ (c t).source
  smooth (t : ℝ) (x) (_ : x ∈ V) :
    ContMDiffAt (TimeProductModel E) 𝓘(ℝ, F) ∞ (fun p => c p.1 p.2) (t, x)

namespace ChartFamily
variable {E : Type w} {M : Type v} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] {c : ℝ → SmoothPartialEquiv E F M X} {V K : Set M}

variable (v : ChartFamily c V)

def interpolate (c : ℝ → SmoothPartialEquiv E F M X) (V : Set M) (t : ℝ) (ρ : X → ℝ) :
    ℝ × X → X := by
  classical exact fun p =>
    (if p.2 ∈ c t '' V then c (towards t p.1 (ρ p.2)) ((c t).symm p.2) else p.2)

include v
omit [T2Space X] [IsManifold 𝓘(ℝ, F) ∞ X] in
lemma isOpen_image (t) : IsOpen (c t '' V) :=
  (c t).isOpen_image v.isOpen (v.subset_source t)

omit [T2Space X] [IsManifold 𝓘(ℝ, F) ∞ X] in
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

omit [T2Space X] [IsManifold 𝓘(ℝ, F) ∞ X] in
lemma interpolate_smooth {t : ℝ} {ρ : X → ℝ}
    (r : ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, ℝ) ∞ ρ)
    (w : ∀ x ∉ (c t '' V), ∀ᶠ y in 𝓝 x, ρ y = 0) :
    ContMDiff (TimeProductModel F) 𝓘(ℝ, F) ∞ (interpolate c V t ρ) := by
  intro p
  by_cases h : p.2 ∈ c t '' V
  · have g : (c t).symm p.2 ∈ V ∧ p.2 ∈ (c t).target := by
      obtain ⟨x, a, eq⟩ := h
      rw [← eq, (c t).symm_apply_apply (v.subset_source _ a)]
      exact ⟨a, (c t).mem_target (v.subset_source _ a)⟩
    let f : ℝ × X → ℝ := fun j => towards t j.1 (ρ j.2)
    have y : ContMDiff (TimeProductModel F) 𝓘(ℝ, ℝ) ∞ f :=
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

def IsotopicNear (c : ℝ → SmoothPartialEquiv E F M X) (K : Set M) (W : Set X) (t s : ℝ) :=
  ∃ f : AutF, CompactlyIsotopic f W ∧ ∀ x ∈ K, f ∘ c t =ᶠ[𝓝 x] c s

variable {t s d : ℝ} {W : Set X}

omit [T2Space X] [IsManifold 𝓘(ℝ, F) ∞ X] in
lemma IsotopicNear.symm (h : IsotopicNear c K W t s) : IsotopicNear c K W s t :=
  let ⟨m, h, f⟩ := h
  ⟨m.symm, h.inv, fun _ i => (f _ i).symm.mono fun _ a =>
    (congrArg m.symm a).trans (m.symm_apply_apply _)⟩

omit [T2Space X] [IsManifold 𝓘(ℝ, F) ∞ X] in
lemma IsotopicNear.trans (h : IsotopicNear c K W t s) (e : IsotopicNear c K W s d) :
    IsotopicNear c K W t d :=
  let ⟨m, h, f⟩ := h
  let ⟨n, j, z⟩ := e
  ⟨m.trans n, h.comp j, fun _ i => ((f _ i).fun_comp n).trans (z _ i)⟩

variable [SigmaCompactSpace X] [FiniteDimensional ℝ F] (k : IsCompact K) (e : K ⊆ V)
  (u : ∀ t, c t '' K ⊆ W) (ho : IsOpen W)
include v k e ho

lemma eventually_isotopicNear (t : ℝ) (u : c t '' K ⊆ W) :
    ∀ᶠ s in 𝓝 t, IsotopicNear c K W t s := by
  let P := c t '' K
  have p : IsCompact P :=
    k.image_of_continuousOn ((c t).continuousOn.mono (e.trans (v.subset_source _)))
  have : LocallyCompactSpace X := ChartedSpace.locallyCompactSpace F X
  obtain ⟨J, hJ, a, b⟩ := exists_compact_between p (ho.inter (v.isOpen_image t))
    (subset_inter u (show P ⊆ _ from image_mono e))
  obtain ⟨ρ, r, _, w, f⟩ := exists_smooth_cutoff 𝓘(ℝ, F) isOpen_interior.isClosed_compl p.isClosed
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
  simp only [comp_apply, h, smoothInterpolate_one, interpolate,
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

end OAI.Geometry.Manifold.AmbientIsotopy
