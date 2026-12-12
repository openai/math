import OAI.Geometry.Manifold.SmoothCutoff
import OAI.Geometry.Skein.SeparatingCut.FamilyInverse
import OAI.Geometry.Skein.SeparatingCut.RelativeFilling

/-!
Pullback of a conormal frame field respects composition and agreement of smooth germs. Product
charts identify the frame induced on a level slice.
-/

/-! ## The little frame calculus -/

namespace OAI.Geometry.Skein.SeparatingCut

open scoped ContDiff _root_.Topology _root_.Manifold Function
open Function Set Filter Manifold.PartialDiffeomorph
noncomputable section

section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {K : Type*} [TopologicalSpace K]
    {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] {L : Type*} [TopologicalSpace L]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    {N : Type*} [TopologicalSpace N] [ChartedSpace K N]
    {P : Type*} [TopologicalSpace P] [ChartedSpace L P]

/-- Smooth germ. -/
def SmoothNear (I : ModelWithCorners ℝ E H) (J : ModelWithCorners ℝ F K)
    (f : M → N) (x : M) := ∀ᶠ y in 𝓝 x, ContMDiffAt I J ∞ f y

namespace SmoothNear

variable {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F K}
    {D : ModelWithCorners ℝ G L}
    {x : M} {f : M → N}

protected lemma of (h : ContMDiff I J ∞ f) : SmoothNear I J f x :=
  Eventually.of_forall h

lemma contMDiffAt (h : SmoothNear I J f x) : ContMDiffAt I J ∞ f x :=
  Eventually.self_of_nhds h

lemma cont (h : SmoothNear I J f x) : ContinuousAt f x := h.contMDiffAt.continuousAt

lemma comp {g : N → P} (h : SmoothNear J D g (f x))
    (e : SmoothNear I J f x) : SmoothNear I D (g ∘ f) x :=
  (Eventually.and e (e.cont.eventually h)).mono fun y j => j.2.comp y j.1

lemma comp_at {g : N → P} {x'} (h : SmoothNear J D g x')
    (e : SmoothNear I J f x) (a : f x = x') :
    SmoothNear I D (g ∘ f) x := .comp (a.symm ▸ h) e

lemma congr {g} (h : SmoothNear I J f x)
    (e : g =ᶠ[𝓝 x] f) : SmoothNear I J g x := by
  unfold SmoothNear at *
  filter_upwards [h, e.eventually_nhds] with y u r
  exact u.congr_of_eventuallyEq r

lemma prodMk_space
    {u : M → F} {v : M → G} (h : SmoothNear I 𝓘(ℝ, F) u x)
    (t : SmoothNear I 𝓘(ℝ, G) v x) :
    SmoothNear I 𝓘(ℝ, F × G) (fun y => (u y, v y)) x :=
  (Eventually.and h t).mono fun _ j => j.1.prodMk_space j.2

end SmoothNear
end

abbrev FrameField (E M : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] := M → E →L[ℝ] Euclidean 2

namespace FrameField

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
    {N : Type*} [TopologicalSpace N] [ChartedSpace F N]
    {P : Type*} [TopologicalSpace P] [ChartedSpace G P]

lemma chartSM (φ : Manifold.SmoothPartialEquiv E F M N) {x} (h : x ∈ φ.source) :
    SmoothNear 𝓘(ℝ, E) 𝓘(ℝ, F) φ x :=
  (eventually_mem_set.mpr (φ.open_source.mem_nhds h)).mono fun _ v => φ.contMDiffAt v

variable (E)

def pull (f : M → N) (A : FrameField F N) : FrameField E M :=
  fun x => (A (f x)).comp (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) f x)

variable {A B : FrameField F N} {f f' : M → N} {g : N → P} {x : M}

lemma pull_id (A : FrameField E M) : pull E id A = A :=
  funext fun x => by simp [pull]; rfl

lemma pull_congr (A : FrameField F N) (e : f =ᶠ[𝓝 x] f') :
    pull E f A =ᶠ[𝓝 x] pull E f' A := by
  filter_upwards [e.eventually_nhds] with y r
  have s : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) f y =
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) f' y := Filter.EventuallyEq.mfderiv_eq r
  unfold pull
  rw [s, show f y = f' y from r.self_of_nhds]

lemma pull_eventuallyEq {z} (hf : Tendsto f (𝓝 x) (𝓝 z))
    (t : A =ᶠ[𝓝 z] B) :
    pull E f A =ᶠ[𝓝 x] pull E f B := by
  filter_upwards [hf.eventually t] with y r
  unfold pull
  rw [show A (f y) = B (f y) from r]

variable {E}

lemma pull_comp_pt (C : FrameField G P) (hg : ContMDiffAt 𝓘(ℝ, F) 𝓘(ℝ, G) ∞ g (f x))
    (hf : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ f x) :
    pull E f (pull F g C) x = pull E (g ∘ f) C x := by
  simp only [pull, mfderiv_comp x (hg.mdifferentiableAt (by simp))
    (hf.mdifferentiableAt (by simp))]
  rfl

lemma pull_comp (C : FrameField G P) (hg : SmoothNear 𝓘(ℝ, F) 𝓘(ℝ, G) g (f x))
    (hf : SmoothNear 𝓘(ℝ, E) 𝓘(ℝ, F) f x) :
    pull E f (pull F g C) =ᶠ[𝓝 x] pull E (g ∘ f) C :=
  (Eventually.and hf (hf.cont.eventually hg)).mono fun _ j => pull_comp_pt _ j.2 j.1

lemma through {z} (C : FrameField G P) (hg : SmoothNear 𝓘(ℝ, F) 𝓘(ℝ, G) g z)
    (hf : SmoothNear 𝓘(ℝ, E) 𝓘(ℝ, F) f x) (e : f x = z) :
    pull E f (pull F g C) =ᶠ[𝓝 x] pull E (g ∘ f) C :=
  pull_comp _ (e.symm ▸ hg) hf

end FrameField

end

end OAI.Geometry.Skein.SeparatingCut

namespace OAI.Geometry.Skein.SeparatingCut

open scoped ContDiff _root_.Topology _root_.Manifold Function
open Function Set Filter Manifold.PartialDiffeomorph
noncomputable section

variable {S : Ambient}

abbrev TimeSpace (S : Ambient) := ℝ × S.Y

abbrev TimeSpaceModel := ℝ × Euclidean 3

abbrev timeModel := 𝓘(ℝ, TimeSpaceModel)

namespace TimeSpace

lemma sm_fst : ContMDiff timeModel 𝓘(ℝ, ℝ) ∞ (Prod.fst : TimeSpace S → ℝ) := by
  have h : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞
    (Prod.fst : ℝ × S.Y → ℝ) := contMDiff_fst
  rw [← modelWithCornersSelf_prod] at h
  exact h

lemma sm_snd : ContMDiff timeModel (𝓡 3) ∞ (Prod.snd : TimeSpace S → S.Y) := by
  have h : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞
    (Prod.snd : ℝ × S.Y → S.Y) := contMDiff_snd
  rw [← modelWithCornersSelf_prod] at h
  exact h

lemma smooth_fst {p : TimeSpace S} : SmoothNear timeModel 𝓘(ℝ, ℝ) Prod.fst p :=
  .of sm_fst

lemma smooth_snd {p : TimeSpace S} : SmoothNear timeModel (𝓡 3) Prod.snd p :=
  .of sm_snd

section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    {τ : M → ℝ} {g : M → S.Y} {x : M}

lemma pair_sm (h : ContMDiffAt I 𝓘(ℝ, ℝ) ∞ τ x)
    (e : ContMDiffAt I (𝓡 3) ∞ g x) :
    ContMDiffAt I timeModel ∞ (fun y => (τ y, g y)) x := by
  have v := h.prodMk e
  rw [← modelWithCornersSelf_prod] at v
  exact v

lemma smooth_pair (h : SmoothNear I 𝓘(ℝ, ℝ) τ x) (e : SmoothNear I (𝓡 3) g x) :
    SmoothNear I timeModel (fun y => (τ y, g y)) x :=
  (Eventually.and h e).mono fun _ j => pair_sm j.1 j.2

end

def tag (g : TimeSpace S → S.Y) (p : TimeSpace S) : TimeSpace S := (p.1, g p)

lemma smooth_tag {g} {p : TimeSpace S} (e : SmoothNear timeModel (𝓡 3) g p) :
    SmoothNear timeModel timeModel (tag g) p := smooth_pair smooth_fst e

def base (t : ℝ) (y : S.Y) : TimeSpace S := (t, y)

lemma smooth_base (t) {y : S.Y} : SmoothNear (𝓡 3) timeModel (base t) y :=
  smooth_pair (.of contMDiff_const) (.of contMDiff_id)

open FrameField

def prod (B : FrameField (Euclidean 3) S.Y) : FrameField TimeSpaceModel (TimeSpace S) :=
  pull TimeSpaceModel Prod.snd B

lemma prod_formula (B : FrameField (Euclidean 3) S.Y) (p) :
    prod B p = (B p.2).comp (ContinuousLinearMap.snd ℝ _ _) := by
  have h := mfderiv_snd (I := 𝓘(ℝ, ℝ)) (I' := 𝓡 3) (x := p)
  rw [← modelWithCornersSelf_prod] at h
  unfold prod pull
  exact congrArg ((B p.2).comp) h

end TimeSpace

end

end OAI.Geometry.Skein.SeparatingCut

/-! ## What are local straightenings -/

namespace OAI.Geometry.Skein.SeparatingCut

open scoped ContDiff _root_.Topology _root_.Manifold Function
open Function Set Filter Manifold.PartialDiffeomorph
noncomputable section

open TimeSpace FrameField

variable {S : Ambient}

-- A,B both frames on time × Y.

/-- Germ of a smooth family, through the identity on the frozen slice. -/
structure SmoothIdentityGerm (g : TimeSpace S → S.Y) (t : ℝ) (y : S.Y) : Prop where
  smoothNear : SmoothNear timeModel (𝓡 3) g (t, y)
  fix : ∀ᶠ u in 𝓝 y, g (t, u) = u

/-- Germ of such a family pulling back conormals A to R. -/
structure StraightensFrame (A R : FrameField TimeSpaceModel (TimeSpace S))
    (g : TimeSpace S → S.Y) (t : ℝ) (y : S.Y) : Prop extends SmoothIdentityGerm g t y where
  pull : FrameField.pull TimeSpaceModel (tag g) A =ᶠ[𝓝 (t, y)] R

variable {t : ℝ} {g g' f : TimeSpace S → S.Y} {y : S.Y}

namespace SmoothIdentityGerm

lemma base_id (h : SmoothIdentityGerm g t y) : g (t, y) = y :=
  h.fix.self_of_nhds

lemma tag_id (h : SmoothIdentityGerm g t y) : tag g (t, y) = (t, y) :=
  Prod.ext rfl h.base_id

lemma tendsto (h : SmoothIdentityGerm g t y) : Tendsto (tag g) (𝓝 (t, y)) (𝓝 (t, y)) := by
  convert (smooth_tag h.smoothNear).cont.tendsto using 1
  rw [h.tag_id]

lemma congr (h : SmoothIdentityGerm g t y) (e : g' =ᶠ[𝓝 (t, y)] g) :
    SmoothIdentityGerm g' t y where
  smoothNear := h.smoothNear.congr e
  fix := by
    filter_upwards [(smooth_base t (y := y)).cont.eventually e, h.fix] with u r v
    exact r.trans v

lemma compose (a : SmoothIdentityGerm g t y) (b : SmoothIdentityGerm f t y) :
    SmoothIdentityGerm (f ∘ tag g) t y :=
  ⟨b.smoothNear.comp_at (smooth_tag a.smoothNear) a.tag_id, by
    filter_upwards [a.fix, b.fix] with u v w
    rw [Function.comp_apply, show tag g (t, u) = (t, u) from Prod.ext rfl v, w]⟩

lemma refl : SmoothIdentityGerm (Prod.snd : TimeSpace S → S.Y) t y :=
  ⟨smooth_snd, Eventually.of_forall fun _ => rfl⟩

lemma near (h : SmoothIdentityGerm g t y) :
    ∀ᶠ w in 𝓝 y, SmoothIdentityGerm g t w :=
  let e := (smooth_base t (y := y)).cont.eventually (Eventually.eventually_nhds h.smoothNear)
  (e.and h.fix.eventually_nhds).mono fun _ k => ⟨k.1, k.2⟩

end SmoothIdentityGerm

namespace StraightensFrame

variable {A B R : FrameField TimeSpaceModel (TimeSpace S)}

lemma congr (h : StraightensFrame A R g t y) (e : g' =ᶠ[𝓝 (t, y)] g) :
    StraightensFrame A R g' t y where
  toSmoothIdentityGerm := h.toSmoothIdentityGerm.congr e
  pull := (pull_congr TimeSpaceModel (f := tag g') (f' := tag g) A (e.mono fun _ i => Prod.ext rfl i)).trans h.pull

lemma refl_of (h : A =ᶠ[𝓝 (t, y)] R) : StraightensFrame A R Prod.snd t y :=
  ⟨.refl, (show FrameField.pull TimeSpaceModel id A =ᶠ[𝓝 (t, y)] R by rwa [pull_id])⟩

lemma corrected (h : SmoothIdentityGerm f t y) (e : StraightensFrame
      (FrameField.pull TimeSpaceModel (tag f) A) R g t y) :
    StraightensFrame A R (f ∘ tag g) t y :=
  ⟨e.toSmoothIdentityGerm.compose h, (through A (smooth_tag h.smoothNear)
        (smooth_tag e.smoothNear) e.tag_id).symm.trans e.pull⟩

lemma compare (h : StraightensFrame A R g t y) (e : B =ᶠ[𝓝 (t, y)] A) :
    StraightensFrame B R g t y :=
  ⟨h.toSmoothIdentityGerm, (pull_eventuallyEq TimeSpaceModel h.tendsto e).trans h.pull⟩

lemma near (h : StraightensFrame A R g t y) :
    ∀ᶠ w in 𝓝 y, StraightensFrame A R g t w :=
  let e := (smooth_base t (y := y)).cont.eventually h.pull.eventually_nhds
  (h.toSmoothIdentityGerm.near.and e).mono fun _ k => ⟨k.1, k.2⟩

end StraightensFrame

end

end OAI.Geometry.Skein.SeparatingCut

namespace OAI.Geometry.Skein.SeparatingCut.Straightening

open scoped ContDiff _root_.Topology _root_.Manifold Function
open Function Set Filter Manifold.PartialDiffeomorph
noncomputable section

variable {P Y : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [TopologicalSpace Y]
  [ChartedSpace P Y]

scoped instance (priority := low) : ChartedSpace (ℝ × P) (ℝ × Y) := prodChartedSpace ℝ ℝ P Y
scoped instance (priority := low) [IsManifold 𝓘(ℝ,P) ∞ Y] : IsManifold 𝓘(ℝ,ℝ×P) ∞ (ℝ×Y) := by
  rw [modelWithCornersSelf_prod]; exact inferInstanceAs (IsManifold (𝓘(ℝ, ℝ).prod 𝓘(ℝ, P)) ∞ (ℝ×Y))
abbrev TimeSpace (Y : Type) := ℝ × Y

namespace TimeSpace

lemma sm_fst : ContMDiff 𝓘(ℝ, ℝ×P) 𝓘(ℝ, ℝ) ∞ (Prod.fst : Straightening.TimeSpace Y → ℝ) := by
  have h : ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, P))) 𝓘(ℝ, ℝ) ∞
    (Prod.fst : ℝ × Y → ℝ) := contMDiff_fst
  rw [← modelWithCornersSelf_prod] at h
  exact h

lemma sm_snd : ContMDiff 𝓘(ℝ, ℝ×P) (𝓘(ℝ, P)) ∞ (Prod.snd : Straightening.TimeSpace Y → Y) := by
  have h : ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, P))) (𝓘(ℝ, P)) ∞
    (Prod.snd : ℝ × Y → Y) := contMDiff_snd
  rw [← modelWithCornersSelf_prod] at h
  exact h

lemma smooth_fst {p : Straightening.TimeSpace Y} : SmoothNear 𝓘(ℝ, ℝ×P) 𝓘(ℝ, ℝ) Prod.fst p :=
  .of sm_fst

lemma smooth_snd {p : Straightening.TimeSpace Y} : SmoothNear 𝓘(ℝ, ℝ×P) (𝓘(ℝ, P)) Prod.snd p :=
  .of sm_snd

section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    {τ : M → ℝ} {g : M → Y} {x : M}

lemma pair_sm (h : ContMDiffAt I 𝓘(ℝ, ℝ) ∞ τ x)
    (e : ContMDiffAt I (𝓘(ℝ, P)) ∞ g x) :
    ContMDiffAt I 𝓘(ℝ, ℝ×P) ∞ (fun y => (τ y, g y)) x := by
  have v := h.prodMk e
  rw [← modelWithCornersSelf_prod] at v
  exact v

lemma smooth_pair (h : SmoothNear I 𝓘(ℝ, ℝ) τ x) (e : SmoothNear I (𝓘(ℝ, P)) g x) :
    SmoothNear I 𝓘(ℝ, ℝ×P) (fun y => (τ y, g y)) x :=
  (Eventually.and h e).mono fun _ j => pair_sm j.1 j.2

end

def tag (g : Straightening.TimeSpace Y → Y) (p : Straightening.TimeSpace Y) :
    Straightening.TimeSpace Y := (p.1, g p)

lemma smooth_tag {g} {p : Straightening.TimeSpace Y} (e : SmoothNear 𝓘(ℝ, ℝ×P) (𝓘(ℝ, P)) g p) :
    SmoothNear 𝓘(ℝ, ℝ×P) 𝓘(ℝ, ℝ×P) (tag g) p := smooth_pair smooth_fst e

def base (t : ℝ) (y : Y) : Straightening.TimeSpace Y := (t, y)

lemma smooth_base (t) {y : Y} : SmoothNear (𝓘(ℝ, P)) 𝓘(ℝ, ℝ×P) (base t) y :=
  smooth_pair (.of contMDiff_const) (.of contMDiff_id)

open FrameField

def prod (B : FrameField P Y) : FrameField (ℝ×P) (Straightening.TimeSpace Y) :=
  pull (ℝ×P) Prod.snd B

lemma prod_formula (B : FrameField P Y) (p) :
    prod B p = (B p.2).comp (ContinuousLinearMap.snd ℝ _ _) := by
  have h := mfderiv_snd (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, P)) (x := p)
  rw [← modelWithCornersSelf_prod] at h
  unfold prod pull
  exact congrArg ((B p.2).comp) h

end TimeSpace

open _root_.OAI.Geometry.Skein.SeparatingCut.Straightening.TimeSpace FrameField

-- A,B both frames on time × Y.

variable (P) in
/-- Germ of a smooth family, through the identity on the frozen slice. -/
structure SmoothIdentityGerm (g : Straightening.TimeSpace Y → Y) (t : ℝ) (y : Y) : Prop where
  smoothNear : SmoothNear 𝓘(ℝ, ℝ×P) (𝓘(ℝ, P)) g (t, y)
  fix : ∀ᶠ u in 𝓝 y, g (t, u) = u

/-- Germ of such a family pulling back conormals A to R. -/
structure StraightensFrame (A R : FrameField (ℝ×P) (Straightening.TimeSpace Y))
    (g : Straightening.TimeSpace Y → Y) (t : ℝ) (y : Y) :
      Prop extends Straightening.SmoothIdentityGerm P g t y where
  pull : FrameField.pull (ℝ×P) (tag g) A =ᶠ[𝓝 (t, y)] R

variable {t : ℝ} {g g' f : Straightening.TimeSpace Y → Y} {y : Y}

namespace SmoothIdentityGerm

lemma base_id (h : Straightening.SmoothIdentityGerm P g t y) : g (t, y) = y :=
  h.fix.self_of_nhds

lemma tag_id (h : Straightening.SmoothIdentityGerm P g t y) : tag g (t, y) = (t, y) :=
  Prod.ext rfl h.base_id

lemma tendsto (h : Straightening.SmoothIdentityGerm P g t y) :
    Tendsto (tag g) (𝓝 (t, y)) (𝓝 (t, y)) := by
  convert (smooth_tag h.smoothNear).cont.tendsto using 1
  rw [h.tag_id]

lemma congr (h : Straightening.SmoothIdentityGerm P g t y) (e : g' =ᶠ[𝓝 (t, y)] g) :
    Straightening.SmoothIdentityGerm P g' t y where
  smoothNear := h.smoothNear.congr e
  fix := by
    filter_upwards [(smooth_base (P := P) t (y := y)).cont.eventually e, h.fix] with u r v
    exact r.trans v

lemma compose (a : Straightening.SmoothIdentityGerm P g t y)
    (b : Straightening.SmoothIdentityGerm P f t y) :
    Straightening.SmoothIdentityGerm P (f ∘ tag g) t y :=
  ⟨b.smoothNear.comp_at (smooth_tag a.smoothNear) a.tag_id, by
    filter_upwards [a.fix, b.fix] with u v w
    rw [Function.comp_apply, show tag g (t, u) = (t, u) from Prod.ext rfl v, w]⟩

lemma refl : Straightening.SmoothIdentityGerm P (Prod.snd : Straightening.TimeSpace Y → Y) t y :=
  ⟨smooth_snd, Eventually.of_forall fun _ => rfl⟩

lemma near (h : Straightening.SmoothIdentityGerm P g t y) :
    ∀ᶠ w in 𝓝 y, Straightening.SmoothIdentityGerm P g t w :=
  let e :=
    (smooth_base (P := P) t (y := y)).cont.eventually (Eventually.eventually_nhds h.smoothNear)
  (e.and h.fix.eventually_nhds).mono fun _ k => ⟨k.1, k.2⟩

end SmoothIdentityGerm

namespace StraightensFrame

variable {A B R : FrameField (ℝ×P) (Straightening.TimeSpace Y)}

lemma congr (h : Straightening.StraightensFrame A R g t y) (e : g' =ᶠ[𝓝 (t, y)] g) :
    Straightening.StraightensFrame A R g' t y where
  toSmoothIdentityGerm := h.toSmoothIdentityGerm.congr e
  pull := (pull_congr (ℝ×P) (f := tag g') (f' := tag g) A (e.mono fun _ i => Prod.ext rfl i)).trans h.pull

lemma refl_of (h : A =ᶠ[𝓝 (t, y)] R) : Straightening.StraightensFrame A R Prod.snd t y :=
  ⟨.refl, (show FrameField.pull (ℝ×P) id A =ᶠ[𝓝 (t, y)] R by rwa [pull_id])⟩

lemma corrected (h : Straightening.SmoothIdentityGerm P f t y)
    (e : Straightening.StraightensFrame (FrameField.pull (ℝ×P) (tag f) A) R g t y) :
    Straightening.StraightensFrame A R (f ∘ tag g) t y :=
  ⟨e.toSmoothIdentityGerm.compose h, (through A (smooth_tag h.smoothNear)
        (smooth_tag e.smoothNear) e.tag_id).symm.trans e.pull⟩

lemma compare (h : Straightening.StraightensFrame A R g t y) (e : B =ᶠ[𝓝 (t, y)] A) :
    Straightening.StraightensFrame B R g t y :=
  ⟨h.toSmoothIdentityGerm, (pull_eventuallyEq (ℝ×P) h.tendsto e).trans h.pull⟩

lemma near (h : Straightening.StraightensFrame A R g t y) :
    ∀ᶠ w in 𝓝 y, Straightening.StraightensFrame A R g t w :=
  let e := (smooth_base (P := P) t (y := y)).cont.eventually h.pull.eventually_nhds
  (h.toSmoothIdentityGerm.near.and e).mono fun _ k => ⟨k.1, k.2⟩

end StraightensFrame

end

end OAI.Geometry.Skein.SeparatingCut.Straightening

namespace OAI.Geometry.Skein.SeparatingCut.Straightening

open scoped ContDiff _root_.Topology _root_.Manifold Function
open Function Set Filter Manifold.PartialDiffeomorph
noncomputable section

open _root_.OAI.Geometry.Skein.SeparatingCut.Straightening.TimeSpace FrameField
variable {P Y : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [TopologicalSpace Y]
  [ChartedSpace P Y]
variable {t : ℝ} {y : Y}
    {τ : Straightening.TimeSpace Y → ℝ} {w : Straightening.TimeSpace Y → Y}
    {B : FrameField P Y}

def retime (τ : Straightening.TimeSpace Y → ℝ) (z : Straightening.TimeSpace Y) := (τ z, z.2)

lemma SmoothIdentityGerm.retime_at (h : Straightening.SmoothIdentityGerm P w t y)
    (e : ∀ u, τ (t, u) = t)
    (r : SmoothNear 𝓘(ℝ, ℝ×P) 𝓘(ℝ, ℝ) τ (t, y)) :
    Straightening.SmoothIdentityGerm P (w ∘ retime τ) t y :=
  ⟨h.smoothNear.comp_at (smooth_pair r smooth_snd) (Prod.ext (e _) rfl),
   h.fix.mono fun u g => by
    show w (τ (t, u), u) = u
    rw [e, g]⟩

lemma tag_pull_eq (h : Straightening.SmoothIdentityGerm P w t y) (B : FrameField P Y) :
    pull (ℝ×P) (tag w) (prod B) =ᶠ[𝓝 (t, y)] pull (ℝ×P) w B :=
  FrameField.pull_comp (x := (t, y)) (f := tag w) (g := Prod.snd) B smooth_snd
    (smooth_tag h.smoothNear)

lemma time_pull_eq (a : SmoothNear 𝓘(ℝ, ℝ×P) 𝓘(ℝ, ℝ×P) (retime τ) (t, y))
    (B : FrameField P Y) :
    pull (ℝ×P) (retime τ) (prod B) =ᶠ[𝓝 (t, y)] prod B :=
  FrameField.pull_comp (x := (t, y)) (f := retime τ) (g := Prod.snd) B smooth_snd a

lemma StraightensFrame.product_retime (h : Straightening.StraightensFrame (prod B) (prod B) w t y)
    (e : ∀ u, τ (t, u) = t)
    (r : SmoothNear 𝓘(ℝ, ℝ×P) 𝓘(ℝ, ℝ) τ (t, y)) :
    Straightening.StraightensFrame (prod B) (prod B) (w ∘ retime τ) t y := by
  let f := retime τ
  let a : SmoothNear 𝓘(ℝ, ℝ×P) 𝓘(ℝ, ℝ×P) f (t, y) := smooth_pair r smooth_snd
  let i : f (t, y) = (t, y) := Prod.ext (e _) rfl
  let b := h.toSmoothIdentityGerm.retime_at e r
  let q : FrameField.pull (ℝ×P) w B =ᶠ[𝓝 (t, y)] prod B :=
    (tag_pull_eq h.toSmoothIdentityGerm B).symm.trans h.pull
  refine ⟨b, ?_⟩
  calc
    _ =ᶠ[𝓝 (t, y)] FrameField.pull (ℝ×P) (w ∘ f) B :=
      tag_pull_eq b B
    _ =ᶠ[𝓝 (t, y)] FrameField.pull (ℝ×P) f (FrameField.pull (ℝ×P) w B) :=
      (through B h.smoothNear a i).symm
    _ =ᶠ[𝓝 (t, y)] FrameField.pull (ℝ×P) f (prod B) :=
      pull_eventuallyEq (ℝ×P) (A := FrameField.pull (ℝ×P) w B) (B := prod B) a.cont.tendsto (i.symm ▸ q)
    _ =ᶠ[𝓝 (t, y)] _ := time_pull_eq a B

def FixedOff (f : ℝ × Y → Y) (L : Set Y) := ∀ x ∉ L, ∀ s, f (s, x) = x

variable [IsManifold 𝓘(ℝ, P) ∞ Y] [T2Space Y] [SigmaCompactSpace Y] [FiniteDimensional ℝ P]

lemma extend_straightening {A : FrameField (ℝ×P) (Straightening.TimeSpace Y)} {D U K : Set Y}
    (hU : IsOpen U) (hK : IsClosed K) (k : K ⊆ U)
    (h : ∀ y ∈ D, A =ᶠ[𝓝 (t, y)] prod B)
    (g : ∀ y ∈ U, Straightening.StraightensFrame A (prod B) w t y) :
    ∃ f, FixedOff f U ∧ (∀ y, Straightening.SmoothIdentityGerm P f t y) ∧ ∀ y ∈ D ∪ K,
      Straightening.StraightensFrame A (prod B) f t y := by
  classical
  obtain ⟨χ, u, _, d, b⟩ := Manifold.exists_smooth_cutoff (𝓘(ℝ, P)) hU.isClosed_compl hK
    (Set.disjoint_left.mpr fun _ i j => i (k j))
  let τ := fun z : Straightening.TimeSpace Y => t + χ z.2 * (z.1-t)
  let W := w ∘ retime τ
  let f := fun z : Straightening.TimeSpace Y => if z.2 ∈ U then W z else z.2
  let sm : ContMDiff 𝓘(ℝ, ℝ×P) 𝓘(ℝ, ℝ) ∞ τ :=
    contMDiff_const.add ((u.comp sm_snd).smul (sm_fst.sub contMDiff_const))
  let e : ∀ y, τ (t,y) = t := fun _ => by simp [τ]
  have onU (y) (hy : y ∈ U) : f =ᶠ[𝓝 (t, y)] W := by
    filter_upwards [continuousAt_snd (p := (t, y)) |>.eventually (hU.mem_nhds hy)]
    exact fun _ i => ite_eq_left i
  have offU (y) (i : y ∉ U) : f =ᶠ[𝓝 (t, y)] Prod.snd := by
    filter_upwards [continuousAt_snd (p := (t, y)) |>.eventually (d y i)] with z r
    unfold f
    split
    next hz =>
      show w (retime τ z) = _
      have a := (g _ hz).base_id
      simpa [retime, τ, r]
    rfl
  refine ⟨f, fun x i _ => ite_eq_right i, ?_, ?_⟩
  · intro y
    by_cases v : y ∈ U
    · exact ((g y v).toSmoothIdentityGerm.retime_at e (.of sm)).congr (onU y v)
    exact Straightening.SmoothIdentityGerm.refl.congr (offU y v)
  intro y i
  rcases i with i|i
  · by_cases v : y ∈ U
    · exact ((((g y v).compare (h y i).symm).product_retime e (.of sm)).compare
        (h y i)).congr (onU y v)
    exact (Straightening.StraightensFrame.refl_of (h y i)).congr (offU y v)
  apply (g y (k i)).congr
  filter_upwards [onU y (k i), continuousAt_snd (p := (t, y)) |>.eventually (b y i)]
    with z r j
  calc
    _ = w (retime τ z) := r
    _ = w z := congrArg w (Prod.ext (by simp [retime, τ, j]) rfl)

variable {f g : Straightening.TimeSpace Y → Y}

omit [IsManifold 𝓘(ℝ, P) ∞ Y] [T2Space Y] [SigmaCompactSpace Y] [FiniteDimensional ℝ P] in
lemma untag_sm {z} (e : ContMDiffAt (TimeProductModel P) (𝓘(ℝ, P)) ∞ f z) :
    ContMDiffAt 𝓘(ℝ, ℝ×P) (𝓘(ℝ, P)) ∞ f z := by
  unfold TimeProductModel at e
  rw [← modelWithCornersSelf_prod] at e
  exact e

variable [LocallyCompactSpace Y]

omit [SigmaCompactSpace Y] in
lemma SmoothIdentityGerm.inverse (h : ∀ y, Straightening.SmoothIdentityGerm P f t y)  {K : Set Y}
    (k : IsCompact K) (p : FixedOff f K) :
    ∃ g, FixedOff g K ∧ (∀ y, Straightening.SmoothIdentityGerm P g t y) ∧ ∀ᶠ s in 𝓝 t,
      FamilyInverse P f g s := by
  have s : ∀ y : Y, SmoothNear (TimeProductModel P) (𝓘(ℝ, P)) f (t, y) := by
    intro y
    have e := (h y).smoothNear
    unfold TimeProductModel
    rw [← modelWithCornersSelf_prod]
    exact e
  obtain ⟨g, v, k⟩ := FamilyInverse.exists_compact_family k p s (fun y => (h y).base_id)
  refine ⟨g, v, fun y => ⟨?_, Eventually.of_forall fun w => ?_⟩, k⟩
  · unfold SmoothNear
    filter_upwards [continuousAt_fst (p := (t, y)) |>.eventually k] with z d
    exact untag_sm (d.inverse_smooth z.2)
  · have v := k.self_of_nhds.gf w
    rwa [(h w).base_id] at v

variable {A R : FrameField (ℝ×P) (Straightening.TimeSpace Y)}

omit [IsManifold 𝓘(ℝ, P) ∞ Y] [T2Space Y] [SigmaCompactSpace Y] [LocallyCompactSpace Y]
  [FiniteDimensional ℝ P] in
lemma adjust_pullback (d : Straightening.SmoothIdentityGerm P g t y)
    (h : Straightening.SmoothIdentityGerm P f t y)
    (u : ∀ᶠ s in 𝓝 t, FamilyInverse P f g s)
    (q : Straightening.StraightensFrame A R w t y) :
    Straightening.StraightensFrame (FrameField.pull (ℝ×P) (tag f) A) R (g ∘ tag w) t y := by
  let r := q.toSmoothIdentityGerm.compose d
  refine ⟨r, (through A (smooth_tag h.smoothNear) (smooth_tag r.smoothNear) r.tag_id).trans
    ((pull_congr (ℝ×P) _ ?_).trans q.pull)⟩
  filter_upwards [continuousAt_fst (p := (t, y)) |>.eventually u] with z k
  exact Prod.ext rfl (k.fg (w z))

def HasLocalStraightening (A : FrameField (ℝ×P) (Straightening.TimeSpace Y)) (B : FrameField P Y)
    (t : ℝ) (D L : Set Y) :=
  ∃ f, FixedOff f L ∧ (∀ y, Straightening.SmoothIdentityGerm P f t y) ∧ ∀ y ∈ D,
    Straightening.StraightensFrame A (prod B) f t y

lemma HasLocalStraightening.patch {D U K L} (l : IsCompact L) (u : U ⊆ L)
    (h : HasLocalStraightening A B t D L)
    (ho : IsOpen U) (hk : IsClosed K) (k : K ⊆ U)
    (q : ∀ y ∈ U, Straightening.StraightensFrame A (prod B) w t y) :
    HasLocalStraightening A B t (D ∪ K) L := by
  obtain ⟨f, m, p, r⟩ := h
  obtain ⟨g, i, d, v⟩ := SmoothIdentityGerm.inverse p l m
  obtain ⟨a, k, b, c⟩ := extend_straightening ho hk k (fun y e => (r y e).pull)
    (fun y e => adjust_pullback (d y) (p y) v (q y e))
  refine ⟨f ∘ tag a, ?_, fun y => (b y).compose (p y),
    fun y e => Straightening.StraightensFrame.corrected (p y) (c y e)⟩
  intro x hx s
  show f (s, a (s, x)) = x
  rw [k x (fun i => hx (u i)), m x hx]

theorem exists_straightening {K V : Set Y} (k : IsCompact K) (g : IsOpen V) (e : K ⊆ V)
    (p : ∀ y ∈ K, ∃ w, Straightening.StraightensFrame A (prod B) w t y)
    (q : ∀ y ∉ K, A =ᶠ[𝓝 (t, y)] prod B) :
    ∃ (f : Straightening.TimeSpace Y → Y) (L : Set Y), (∀ y, Straightening.StraightensFrame A
        (prod B) f t y) ∧ L ⊆ V ∧ IsCompact L ∧ FixedOff f L := by
  classical
  obtain ⟨L, u, v, h⟩ := exists_compact_between k g e
  choose w i using (fun y : Y => if z : y ∈ K then p y z else ⟨Prod.snd, Straightening.StraightensFrame.refl_of (q y z)⟩)
  let W (y : Y) := interior L ∩ interior {z | StraightensFrame A (prod B) (w y) t z}
  have l (y) : IsOpen (W y) := isOpen_interior.inter isOpen_interior
  choose m n a b using (fun y : ↑K => exists_mem_nhds_isClosed_subset
    ((l y.val).mem_nhds (show y.val ∈ W y.val from ⟨v y.prop, mem_interior_iff_mem_nhds.mpr (i y.val).near⟩)))
  obtain ⟨s, c⟩ := k.elim_finite_subcover (fun y => interior (m y)) (fun _ => isOpen_interior)
    (fun x hx => mem_iUnion.mpr ⟨(⟨x, hx⟩ : K), mem_interior_iff_mem_nhds.mpr (n ⟨x, hx⟩)⟩)
  have k (I : Finset (↑K)) : HasLocalStraightening A B t (Kᶜ ∪ ⋃ y ∈ I, m y) L := by
    induction I using Finset.induction_on with
    | empty => simpa using
        (show HasLocalStraightening A B t Kᶜ L from ⟨Prod.snd, fun _ _ _ => rfl, fun _ => Straightening.SmoothIdentityGerm.refl, fun y g => Straightening.StraightensFrame.refl_of (q y g)⟩)
    | insert r I _ ih =>
      have z :=
        ih.patch u (U := W r.val) (inter_subset_left.trans interior_subset) (l _) (a r) (b r)
        (fun x hx => show Straightening.StraightensFrame A (prod B) (w r) t x from interior_subset hx.2)
      simpa [union_assoc, union_comm (m r)] using z
  obtain ⟨f, u₀, m₀, j⟩ := k s
  refine ⟨f, L, fun y => ?_, h, u, u₀⟩
  by_cases p : y ∈ K
  · obtain ⟨l, x, q⟩ := mem_iUnion₂.mp (c p)
    exact j y (Or.inr (mem_iUnion₂.mpr ⟨l, x, interior_subset q⟩))
  exact j y (Or.inl p)

end

end OAI.Geometry.Skein.SeparatingCut.Straightening
