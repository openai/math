import OAI.Geometry.Skein.FramedFamily.SmoothGerms

/-!
Local diffeomorphisms and derivatives along slices control changes of coordinates in smooth
families.
-/

namespace OAI.Geometry.Skein.FramedFamily

noncomputable section

open Manifold.Gluing Set Filter Function _root_.Topology _root_.Manifold
open scoped ContDiff

variable {k l m n : ℕ} {A : OpenManifold k} {B : OpenManifold l} {C : OpenManifold m}
  {D : OpenManifold n}

variable {x : A.X} {f : A.X → B.X} {g : B.X → C.X}

lemma localDiffeoAt_partialDiffeo (c : PartialDiffeo A B) (hx : x ∈ c.source) :
    LocalDiffeoAt A B c x :=
  SmoothStructure.localDiffeoAt_of_partial c hx

lemma localDiffeoAt_diffeo (e : Diffeo A B) (x) : LocalDiffeoAt A B e x := e.isLocalDiffeomorph x

lemma localDiffeoAt_id : LocalDiffeoAt A A id x := A.atlas.id_local x

lemma localDiffeoAt_val (u : TopologicalSpace.Opens A.X) (x : u) :
    LocalDiffeoAt (A.restrict u) A Subtype.val x := SmoothStructure.localDiffeoAt_inclusion u x

namespace LocalDiffeoAt

lemma near (h : LocalDiffeoAt A B f x) : ∀ᶠ y in 𝓝 x, LocalDiffeoAt A B f y := by
  obtain ⟨c, hx, g⟩ := h
  filter_upwards [c.open_source.mem_nhds hx] with y hy using ⟨c, hy, g⟩

lemma smoothAt (h : LocalDiffeoAt A B f x) : SmoothAt A B f x :=
  h.near.mono fun _ => IsLocalDiffeomorphAt.contMDiffAt

lemma continuous (h : LocalDiffeoAt A B f x) : ContinuousAt f x := h.smoothAt.continuous

lemma congr {f' : A.X → B.X} (h : LocalDiffeoAt A B f x) (e : f =ᶠ[𝓝 x] f') :
    LocalDiffeoAt A B f' x :=
  SmoothStructure.LocalDiffeoAt.congr_of_eventuallyEq h e

lemma comp (h : LocalDiffeoAt B C g (f x)) (p : LocalDiffeoAt A B f x) :
    LocalDiffeoAt A C (g ∘ f) x :=
  SmoothStructure.LocalDiffeoAt.comp p h

lemma prod (h : LocalDiffeoAt A B f x) {g : C.X → D.X} {y : C.X} (p : LocalDiffeoAt C D g y) :
    LocalDiffeoAt (A.prod C) (B.prod D) (Prod.map f g) (x, y) :=
      SmoothStructure.LocalDiffeoAt.prod h p

lemma bij (h : LocalDiffeoAt A B f x) : Bijective (derivAt A B f x) :=
  (IsLocalDiffeomorphAt.mfderivToContinuousLinearEquiv h (by simp)).bijective

lemma dim (h : LocalDiffeoAt A B f x) : k = l :=
  (A.atlas.dim.symm.trans
    (LinearEquiv.ofBijective _ h.bij).finrank_eq).trans B.atlas.dim

def inv (h : LocalDiffeoAt A B f x) : B.X → A.X :=
  IsLocalDiffeomorphAt.localInverse h

lemma localDiffeoAt_inv (h : LocalDiffeoAt A B f x) : LocalDiffeoAt B A h.inv (f x) :=
  IsLocalDiffeomorphAt.localInverse_isLocalDiffeomorphAt h

lemma left (h : LocalDiffeoAt A B f x) : h.inv ∘ f =ᶠ[𝓝 x] id :=
  IsLocalDiffeomorphAt.localInverse_eventuallyEq_left h

lemma right (h : LocalDiffeoAt A B f x) : f ∘ h.inv =ᶠ[𝓝 (f x)] id :=
  IsLocalDiffeomorphAt.localInverse_eventuallyEq_right h

lemma at_inv (h : LocalDiffeoAt A B f x) : h.inv (f x) = x := h.left.eq_of_nhds

lemma tendsto_inv (h : LocalDiffeoAt A B f x) : Tendsto h.inv (𝓝 (f x)) (𝓝 x) := by
  simpa only [h.at_inv] using h.localDiffeoAt_inv.continuous.tendsto

lemma lift (h : LocalDiffeoAt A B f x) {p : B.X → Prop} (hp : ∀ᶠ y in 𝓝 x, p (f y)) :
    ∀ᶠ y in 𝓝 (f x), p y := by
  filter_upwards [h.tendsto_inv.eventually hp, h.right]
  exact fun y g e => (show f (h.inv y) = y from e) ▸ g

lemma map (h : LocalDiffeoAt A B f x) : (𝓝 x).map f = 𝓝 (f x) :=
  le_antisymm h.continuous (fun _ hs => h.lift hs)

lemma inj (h : LocalDiffeoAt A B f x) : ∃ u ∈ 𝓝 x, InjOn f u :=
  ⟨_, h.left, LeftInvOn.injOn (f₁' := h.inv) fun _ e => e⟩

lemma isOpen_image (s : Set A.X) (hs : IsOpen s) (h : ∀ x ∈ s, LocalDiffeoAt A B f x) :
    IsOpen (f '' s) := by
  refine isOpen_iff_mem_nhds.mpr ?_
  rintro _ ⟨x, hx, rfl⟩
  rw [← (h x hx).map]
  exact image_mem_map (hs.mem_nhds hx)

lemma of_left (h : LocalDiffeoAt A B f x) {g : B.X → A.X} (hg : g ∘ f =ᶠ[𝓝 x] id) :
    LocalDiffeoAt B A g (f x) :=
  h.localDiffeoAt_inv.congr (h.lift (h.left.trans hg.symm))

lemma global (h : ∀ x, LocalDiffeoAt A B f x) : A.atlas.LocalDiffeo B.atlas f := h

end LocalDiffeoAt

lemma SmoothAt.localDiffeoAt (h : SmoothAt A B f x) (hb : Bijective (derivAt A B f x)) :
    LocalDiffeoAt A B f x :=
  SmoothStructure.localDiffeoAt_of_mfderiv h
    ⟨(LinearEquiv.ofBijective _ hb).toContinuousLinearEquiv, rfl⟩

lemma SmoothAt.localDiffeoAt_inj (h : SmoothAt A B f x) (hi : Injective (derivAt A B f x))
    (e : k = l) :
    LocalDiffeoAt A B f x :=
  h.localDiffeoAt ⟨hi, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := (derivAt A B f x).toLinearMap)
    (A.atlas.dim.trans (e.trans B.atlas.dim.symm))).mp hi⟩

/-- Build an `PartialDiffeo` for an injective family of germs. -/
def openPartialDiffeo [Nonempty A.X] {s : Set A.X} (hs : IsOpen s)
    (h : ∀ x ∈ s, LocalDiffeoAt A B f x) (hi : InjOn f s) : PartialDiffeo A B where
  toFun := f
  invFun := invFunOn f s
  source := s
  target := f '' s
  map_source' := fun _ => mem_image_of_mem _
  left_inv' := hi.leftInvOn_invFunOn
  map_target' := by rintro _ ⟨x,hx,rfl⟩; rwa [hi.leftInvOn_invFunOn hx]
  right_inv' := by rintro _ ⟨x,hx,rfl⟩; rw [hi.leftInvOn_invFunOn hx]
  open_source := hs
  open_target := LocalDiffeoAt.isOpen_image s hs h
  contMDiffOn_toFun := fun x hx => (h x hx).smoothAt.atPoint.contMDiffWithinAt
  contMDiffOn_invFun := by
    rintro _ ⟨x, hx, rfl⟩
    have hl : invFunOn f s ∘ f =ᶠ[𝓝 x] id :=
      (show ∀ᶠ y in 𝓝 x, y ∈ s from hs.mem_nhds hx).mono fun _ h => hi.leftInvOn_invFunOn h
    exact ((h x hx).of_left hl).smoothAt.atPoint.contMDiffWithinAt

end

end OAI.Geometry.Skein.FramedFamily

namespace OAI.Geometry.Skein.FramedFamily

noncomputable section

open Manifold.Gluing Set Filter Function _root_.Topology _root_.Manifold
open scoped ContDiff

variable {k l m n : ℕ} {A : OpenManifold k} {B : OpenManifold l} {C : OpenManifold m}
  {D : OpenManifold n}

variable {p : A.X} {x : B.X}
  {f : A.X × B.X → C.X} {s : Set A.X}

lemma smoothAt_slice : SmoothAt B (A.prod B) (Prod.mk p) x :=
  (smoothAt_const p).pair smoothAt_id

lemma d_slice_apply (v : ModelSpace B) :
    derivAt B (A.prod B) (Prod.mk p) x v = (0, v) := by
  have h := SmoothAt.d_pair (A := B) (B := A) (C := B) (x := x) (smoothAt_const p) smoothAt_id
  rw [d_const, d_id] at h
  exact DFunLike.congr_fun h v

lemma SmoothAt.slice (h : SmoothAt (A.prod B) C f (p, x)) :
    SmoothAt B C (fun y => f (p, y)) x :=
  h.comp smoothAt_slice

lemma SmoothAt.d_slice (h : SmoothAt (A.prod B) C f (p, x)) (v : ModelSpace B) :
    derivAt B C (fun y => f (p, y)) x v = derivAt (A.prod B) C f (p, x) (0, v) := by
  exact (DFunLike.congr_fun (h.d_comp smoothAt_slice) v).trans (congrArg _ (d_slice_apply v))

/-- Fiberwise map recording parameters. -/
abbrev over {α β γ : Type*} (f : α × β → γ) (z : α × β) := (z.1, f z)

lemma SmoothAt.graph (h : SmoothAt (A.prod B) C f (p, x)) :
    SmoothAt (A.prod B) (A.prod C) (over f) (p, x) :=
  smoothAt_fst.pair h

lemma SmoothGermWithin.slice (h : SmoothGermWithin (A.prod B) C f (Prod.fst ⁻¹' s) (p, x))
    (hp : p ∈ s) :
    SmoothAt B C (fun y => f (p, y)) x :=
  (h.comp (s := univ) smoothAt_slice.smoothGermWithin trivial
    (Eventually.of_forall fun _ => hp)).smoothAt univ_mem

lemma SmoothAt.d_over (h : SmoothAt (A.prod B) C f (p, x)) (u : ModelSpace A) (v : ModelSpace B) :
    derivAt (A.prod B) (A.prod C) (over f) (p, x) (u, v) = (u, derivAt (A.prod B) C f (p, x)
        (u, v)) := by
  have e := smoothAt_fst.d_pair h
  rw [d_fst] at e
  exact DFunLike.congr_fun e (u, v)

lemma SmoothAt.localDiffeoAt_over (h : SmoothAt (A.prod B) C f (p, x))
    (h' : LocalDiffeoAt B C (fun y => f (p, y)) x) :
    LocalDiffeoAt (A.prod B) (A.prod C) (over f) (p, x) := by
  refine h.graph.localDiffeoAt_inj ((injective_iff_map_eq_zero _).mpr ?_) (by rw [h'.dim])
  rintro ⟨u, v⟩ e
  rw [h.d_over] at e
  obtain rfl : u = 0 := congrArg Prod.fst e
  have ee := congrArg Prod.snd e
  change derivAt (A.prod B) C f (p, x) (0, v) = 0 at ee
  rw [← h.d_slice] at ee
  obtain rfl := h'.bij.1 (ee.trans (map_zero _).symm)
  rfl

lemma localDiffeoAt_slice (h : LocalDiffeoAt (A.prod B) (A.prod C) (over f) (p, x)) :
    LocalDiffeoAt B C (fun y => f (p, y)) x := by
  have hf : SmoothAt (A.prod B) C f (p, x) := h.smoothAt.snd
  refine hf.slice.localDiffeoAt_inj ?_ (Nat.add_left_cancel h.dim)
  intro u v e
  have eq : ((0, u) : ModelSpace A × ModelSpace B) = (0, v) := h.bij.1 (by
    rw [hf.d_over, hf.d_over, ← hf.d_slice, ← hf.d_slice, e])
  exact congrArg Prod.snd eq

lemma localDiffeoAt_slice_near (h : SmoothAt (A.prod B) C f (p, x))
    (h' : LocalDiffeoAt B C (fun y => f (p, y)) x) :
    ∀ᶠ z in 𝓝 (p, x), LocalDiffeoAt B C (fun y => f (z.1, y)) z.2 :=
  (h.localDiffeoAt_over h').near.mono fun _ => localDiffeoAt_slice

/-- Fiberwise local diffeomorphism, varying smoothly with parameters in s. -/
structure FiberwiseDiffeoAt (A : OpenManifold k) (B : OpenManifold l) (C : OpenManifold m)
    (f : A.X × B.X → C.X) (s : Set A.X) (z : A.X × B.X) : Prop where
  mem : z.1 ∈ s
  smoothGermWithin : SmoothGermWithin (A.prod B) C f (Prod.fst ⁻¹' s) z
  localDiffeoAt : LocalDiffeoAt B C (fun y => f (z.1, y)) z.2

variable {z : A.X × B.X}

abbrev fiberNhds {α β : Type*} [TopologicalSpace α] [TopologicalSpace β]
    (s : Set α) (z : α × β) := 𝓝[Prod.fst ⁻¹' s] z

lemma tends_slice {α β : Type*} [TopologicalSpace α] [TopologicalSpace β]
    {s : Set α} {x : β} {p : α} (hp : p ∈ s) :
    Tendsto (Prod.mk p) (𝓝 x) (fiberNhds s (p, x)) :=
  tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
    ((continuous_const.prodMk continuous_id).continuousAt) (Eventually.of_forall fun _ => hp)

lemma SmoothGermWithin.over_tends (h : SmoothGermWithin (A.prod B) C f (Prod.fst ⁻¹' s) z)
    (hp : z.1 ∈ s) :
    Tendsto (over f) (fiberNhds s z) (fiberNhds s (over f z)) :=
  ((smoothAt_fst.smoothGermWithin.pair h).continuous hp).tendsto_nhdsWithin (fun _ => id)

lemma SmoothAt.fiber (h : SmoothAt (A.prod B) C f z)
    (h' : LocalDiffeoAt B C (fun y => f (z.1, y)) z.2) (hp : z.1 ∈ s) :
    FiberwiseDiffeoAt A B C f s z := ⟨hp, h.smoothGermWithin, h'⟩

namespace FiberwiseDiffeoAt

lemma congr (h : FiberwiseDiffeoAt A B C f s z) {f' : A.X × B.X → C.X}
    (e : f =ᶠ[fiberNhds s z] f') :
    FiberwiseDiffeoAt A B C f' s z :=
  ⟨h.mem, h.smoothGermWithin.congr e, h.localDiffeoAt.congr (e.comp_tendsto (tends_slice h.mem))⟩

lemma tendsto_fiberNhds (h : FiberwiseDiffeoAt A B C f s z) :
    Tendsto (over f) (fiberNhds s z) (fiberNhds s (over f z)) := h.smoothGermWithin.over_tends h.mem

lemma comp (h : FiberwiseDiffeoAt A B C f s z)
    {g : A.X × C.X → D.X} (p : FiberwiseDiffeoAt A C D g s (over f z)) :
    FiberwiseDiffeoAt A B D (g ∘ over f) s z :=
  ⟨h.mem, by
    exact SmoothGermWithin.comp (x := z) (A := A.prod B) (B := A.prod C)
      (f := over f) (s := Prod.fst ⁻¹' s) p.smoothGermWithin
      (smoothAt_fst.smoothGermWithin.pair h.smoothGermWithin) h.mem self_mem_nhdsWithin,
    p.localDiffeoAt.comp (x := z.2) (f := fun y => f (z.1, y)) h.localDiffeoAt⟩

lemma near (h : FiberwiseDiffeoAt A B C f s z) :
    ∀ᶠ y in fiberNhds s z, FiberwiseDiffeoAt A B C f s y := by
  obtain ⟨f', hf, e⟩ := h.smoothGermWithin
  have even := localDiffeoAt_slice_near hf (h.congr e.symm).localDiffeoAt
  filter_upwards [even.filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin,
    eventually_eventually_nhdsWithin.mpr e,
    hf.near.filter_mono nhdsWithin_le_nhds]
  exact fun y h hy e hf => (hf.fiber h hy).congr e

lemma inverse (h : FiberwiseDiffeoAt A B C f s z) :
    ∃ g, FiberwiseDiffeoAt A C B g s (over f z) ∧
      over g ∘ over f =ᶠ[fiberNhds s z] id ∧
      over f ∘ over g =ᶠ[fiberNhds s (over f z)] id := by
  obtain ⟨f', hf, e⟩ := h.smoothGermWithin
  have H := hf.localDiffeoAt_over (h.congr e.symm).localDiffeoAt
  let g := fun y => (H.inv y).2
  have ie : H.inv =ᶠ[𝓝 (over f' z)] over g :=
    H.right.mono fun y he => let e := congrArg Prod.fst he; Prod.ext e rfl
  have hb : FiberwiseDiffeoAt A C B g s (over f' z) :=
    ((H.localDiffeoAt_inv.smoothAt.snd).fiber (localDiffeoAt_slice (H.localDiffeoAt_inv.congr ie)) h.mem)
  have el : over g ∘ over f' =ᶠ[𝓝 z] id :=
    (ie.symm.comp_tendsto H.continuous).trans H.left
  have er : over f' ∘ over g =ᶠ[𝓝 (over f' z)] id :=
    (ie.symm.fun_comp _).trans H.right
  have e' : over f' =ᶠ[fiberNhds s z] over f := e.mono fun _ he => Prod.ext rfl he
  rw [← e'.eq_of_nhdsWithin h.mem]
  refine ⟨g, hb, (e'.symm.fun_comp _).trans (el.filter_mono nhdsWithin_le_nhds), ?_⟩
  have ht : Tendsto (over g) (fiberNhds s (over f' z)) (fiberNhds s z) := by
    have ht := hb.tendsto_fiberNhds
    rwa [show over g (over f' z) = z from el.eq_of_nhds] at ht
  exact (e'.symm.comp_tendsto ht).trans (er.filter_mono nhdsWithin_le_nhds)

lemma lift (h : FiberwiseDiffeoAt A B C f s z) {p : A.X × C.X → Prop}
    (hp : ∀ᶠ y in fiberNhds s z, p (over f y)) :
    ∀ᶠ y in fiberNhds s (over f z), p y := by
  obtain ⟨g, hg, l, r⟩ := h.inverse
  have ht := hg.tendsto_fiberNhds
  rw [show over g (over f z) = z from l.eq_of_nhdsWithin h.mem] at ht
  filter_upwards [r, ht.eventually hp]
  exact fun y e a => (show over f (over g y) = y from e) ▸ a

lemma map (h : FiberwiseDiffeoAt A B C f s z) :
    (fiberNhds s z).map (over f) = fiberNhds s (over f z) :=
  le_antisymm h.tendsto_fiberNhds (fun _ hs => h.lift hs)

lemma inj (h : FiberwiseDiffeoAt A B C f s z) :
    ∃ u ∈ fiberNhds s z, InjOn (over f) u :=
  let ⟨g, _, l, _⟩ := h.inverse
  ⟨_, l, LeftInvOn.injOn (f₁' := over g) fun _ e => e⟩

lemma of_left (h : FiberwiseDiffeoAt A B C f s z)
    {g : A.X × C.X → B.X} (l : over g ∘ over f =ᶠ[fiberNhds s z] id) :
    FiberwiseDiffeoAt A C B g s (over f z) :=
  let ⟨_, hg, l', _⟩ := h.inverse
  hg.congr (h.lift ((l'.trans l.symm).mono fun _ he => congrArg Prod.snd he))

end FiberwiseDiffeoAt

end

end OAI.Geometry.Skein.FramedFamily

namespace OAI.Geometry.Skein.FramedFamily

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Set Function Filter _root_.Topology

variable {k l m n : ℕ} {A : OpenManifold k} {B : OpenManifold l} {x : A.X}
open scoped ContDiff _root_.Manifold
section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {e : Module.finrank ℝ E = n}
variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {e' : Module.finrank ℝ F = m}

local notation "E'" => OpenManifold.self E e

variable {f g : A.X → E}

lemma SmoothAt.d_add (hf : SmoothAt A E' f x) (hg : SmoothAt A E' g x) :
    derivAt A E' (fun y => f y + g y) x = derivAt A E' f x + derivAt A E' g x :=
  mfderiv_add hf.diff hg.diff

lemma SmoothAt.d_sub (hf : SmoothAt A E' f x) (hg : SmoothAt A E' g x) :
    derivAt A E' (fun y => f y - g y) x = derivAt A E' f x - derivAt A E' g x :=
  mfderiv_sub hf.diff hg.diff

lemma SmoothAt.d_post (hf : SmoothAt A E' f x) (L : E →L[ℝ] F) (e' : Module.finrank ℝ F = m) :
    derivAt A (.self F e') (L ∘ f) x = L.comp (derivAt A E' f x) :=
  (L.hasMFDerivAt.comp x hf.diff.hasMFDerivAt).mfderiv

lemma SmoothAt.d_prodVec (hf : SmoothAt A E' f x) {g : A.X → F}
    (hg : SmoothAt A (.self F e') g x) :
    derivAt A (vec (E × F)) (fun y => (f y, g y)) x =
      (derivAt A E' f x).prod (derivAt A (.self F e') g x) := by
  refine ContinuousLinearMap.ext fun v => ?_
  exact Prod.ext
    (DFunLike.congr_fun ((hf.prodVec hg).d_post (.fst ℝ E F) e).symm v)
    (DFunLike.congr_fun ((hf.prodVec hg).d_post (.snd ℝ E F) e').symm v)

lemma SmoothAt.d_smul {b : A.X → ℝ} {r : Module.finrank ℝ ℝ = m}
    (hb : SmoothAt A (.self ℝ r) b x) (hf : SmoothAt A E' f x) :
    derivAt A E' (fun y => b y • f y) x = b x • derivAt A E' f x +
      (show ModelSpace A →L[ℝ] ℝ from derivAt A (.self ℝ r) b x).smulRight
      (show ModelSpace E' from f x) := by
  have h : HasMFDerivAt A.atlas.I 𝓘(ℝ, ℝ × E) (fun y => (b y, f y)) x
      ((derivAt A (.self ℝ r) b x).prod (derivAt A E' f x)) := by
    rw [← hb.d_prodVec hf]; exact (hb.prodVec hf).diff.hasMFDerivAt
  exact (((ContinuousLinearMap.fst ℝ ℝ E).hasFDerivAt.smul
    (ContinuousLinearMap.snd ℝ ℝ E).hasFDerivAt).hasMFDerivAt.comp x h).mfderiv

end

variable {C : OpenManifold m} {z : C.X} {f : A.X × C.X → B.X}

lemma SmoothAt.slice_left (hf : SmoothAt (A.prod C) B f (x, z)) :
    SmoothAt A B (fun y => f (y, z)) x :=
  hf.comp (A := A) (B := A.prod C) (f := fun y => (y, z)) (smoothAt_id.pair (smoothAt_const _))

lemma SmoothAt.d_slice_left (hf : SmoothAt (A.prod C) B f (x, z)) (v : ModelSpace A) :
    derivAt A B (fun y => f (y, z)) x v = derivAt (A.prod C) B f (x, z) (v, 0) := by
  have e :=
    hf.d_comp (A := A) (B := A.prod C) (f := fun y => (id y, z))
      (smoothAt_id.pair (smoothAt_const _))
  rw [smoothAt_id.d_pair (smoothAt_const z), d_id, d_const] at e
  exact DFunLike.congr_fun e v

/-- Velocity in final ℝ at zero. Defined via slice derivative. -/
def speed (B : OpenManifold l) {X : Type} (f : X × ℝ → B.X) (x : X) : ModelSpace B :=
  derivAt R B (fun t => f (x, t)) 0 (1 : ℝ)

section
variable {f : A.X × ℝ → B.X}

lemma speed_congr {g : A.X × ℝ → B.X} (e : f =ᶠ[𝓝 (x, 0)] g) :
    speed B f x = speed B g x :=
  DFunLike.congr_fun (d_congr (e.comp_tendsto (tendsto_const_nhds.prodMk_nhds tendsto_id))) (1 : ℝ)

lemma SmoothAt.speed_eq (hf : SmoothAt (A.prod R) B f (x, 0)) :
    speed B f x = derivAt (A.prod R) B f (x, 0) (0, (1 : ℝ)) :=
  hf.d_slice _

lemma SmoothAt.speed_comp (hf : SmoothAt (A.prod R) B f (x, 0)) {g}
    (hg : SmoothAt B C g (f (x, 0))) :
    speed C (g ∘ f) x = derivAt B C g (f (x, 0)) (speed B f x) := by
  rw [(hg.comp hf).speed_eq, hg.d_comp hf, hf.speed_eq]; rfl

lemma SmoothAt.speed_pair (hf : SmoothAt (A.prod R) B f (x, 0)) {g}
    (hg : SmoothAt (A.prod R) C g (x, 0)) :
    speed (B.prod C) (fun y => (f y, g y)) x = (speed B f x, speed C g x) := by
  erw [(hf.pair hg).speed_eq, hf.speed_eq, hg.speed_eq, hf.d_pair hg]; rfl

lemma speed_zero (f : A.X → B.X) :
    speed B (fun z => f z.1) x = 0 :=
  DFunLike.congr_fun (d_const (f x) (A := R) (x := 0)) (1 : ℝ)

end

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {e : Module.finrank ℝ E = n}
local notation "E'" => OpenManifold.self E e
variable {f g : A.X × ℝ → E}

lemma SmoothAt.speed_add (hf : SmoothAt (A.prod R) E' f (x, 0))
    (hg : SmoothAt (A.prod R) E' g (x, 0)) :
    speed E' (fun y => f y + g y) x = speed E' f x + speed E' g x := by
  erw [(hf.add hg).speed_eq, hf.speed_eq, hg.speed_eq, hf.d_add hg]; rfl

lemma speed_scale (hf : SmoothAt (A.prod R) E' f (x, 0)) (b : A.X → ℝ) :
    speed E' (fun y => b y.1 • f y) x = b x • speed E' f x := by
  let L := b x • (ContinuousLinearMap.id ℝ E)
  exact DFunLike.congr_fun (hf.slice.d_post L e) (1 : ℝ)

lemma speed_line (p v : A.X → E) (e : Module.finrank ℝ E = n) :
    speed (.self E e) (fun y => p y.1 + y.2 • v y.1) x = v x := by
  let L := ContinuousLinearMap.toSpanSingleton ℝ (v x)
  unfold speed
  erw [d_self (by simp) e]
  exact (DFunLike.congr_fun (L.hasFDerivAt.const_add (p x)).fderiv
    (1 : ℝ)).trans (one_smul ℝ _)

end

end OAI.Geometry.Skein.FramedFamily
