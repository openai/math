module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.LocalHomeo
public import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension

/-! Finite dimensional smooth manifolds (varying dimension).

`M.Tx x` is the tangent space at x. `Stage.dim_bound` gives a uniform
bound on these dimensions. `Stage.SmoothAt` expresses smoothness in
charts on a neighborhood of the point.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Filter Set Function TopologicalSpace
open scoped Topology ContDiff

namespace BSD.Plate

variable {X Y Z W : Type} [TopologicalSpace X] [TopologicalSpace Y]
  [TopologicalSpace Z] [TopologicalSpace W]

/-- A smooth manifold structure presented by a choice of one chart germ at
each point.

Real tangent spaces `Tx` are data, identified with the model vector spaces by
`dcoord`. These identifications may be arbitrary — they are used to define
what the differential of a map is, such that at the center each chart has
the prescribed differential.

`transition` is smooth compatibility: for `y` near `x`, coordinate changes
between their charts should be C∞ at the image of `y`.
-/
structure Stage (X : Type) [TopologicalSpace X] where
  t2 : T2Space X
  secondCountable : SecondCountableTopology X
  Tx : X → Type
  [tAdd : ∀ x, AddCommGroup (Tx x)]
  [tMod : ∀ x, Module ℝ (Tx x)]
  Model : X → Type
  [mNorm : ∀ x, NormedAddCommGroup (Model x)]
  [mSpace : ∀ x, NormedSpace ℝ (Model x)]
  [mFinite : ∀ x, FiniteDimensional ℝ (Model x)]
  finrank_bound : ∃ n, ∀ x, Module.finrank ℝ (Tx x) ≤ n
  coord : ∀ x, X → Model x
  param : ∀ x, Model x → X
  dcoord : ∀ x, Tx x ≃ₗ[ℝ] Model x
  homeo : ∀ x, LocalHomeo (coord x) (param x) x
  transition : ∀ x, ∀ᶠ y in 𝓝 x,
    ContDiffAt ℝ ∞ (coord x ∘ param y) (coord y y) ∧
    ContDiffAt ℝ ∞ (coord y ∘ param x) (coord x y)

attribute [instance] Stage.tAdd Stage.tMod Stage.mNorm Stage.mSpace Stage.mFinite

instance (M : Stage X) (x : X) : FiniteDimensional ℝ (M.Tx x) :=
  FiniteDimensional.of_injective (M.dcoord x).toLinearMap (M.dcoord x).injective

variable {E F G : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]

variable (E) in
/-- The smooth manifold structure on a finite-dimensional normed real space. -/
@[instance_reducible] def Room : Stage E where
  t2 := inferInstance
  secondCountable := inferInstance
  Tx _ := E
  Model _ := E
  finrank_bound := ⟨_, fun _ => le_rfl⟩
  coord _ := id
  param _ := id
  dcoord _ := LinearEquiv.refl ℝ E
  homeo x := .refl x
  transition _ := .of_forall fun _ => ⟨contDiffAt_id, contDiffAt_id⟩

namespace Stage

variable (M : Stage X) (N : Stage Y)

/-- Real dimension at a point. -/
def dim (x : X) : ℕ := Module.finrank ℝ (M.Tx x)

theorem dim_bound : ∃ n, ∀ x, M.dim x ≤ n := M.finrank_bound

theorem finrank_model (x : X) : Module.finrank ℝ (M.Model x) = M.dim x :=
  (M.dcoord x).finrank_eq.symm

@[simp] theorem dim_room (x : E) : (Room E).dim x = Module.finrank ℝ E := rfl

/-- Smoothness near a point. For maps between `Room`s, `ContDiffAt ℝ ∞`
on some neighborhood. -/
structure SmoothAt (f : X → Y) (x : X) : Prop where
  local' : ∀ᶠ z in 𝓝 x,
    ContinuousAt f z ∧ ContDiffAt ℝ ∞ (N.coord (f z) ∘ f ∘ M.param z) (M.coord z z)

/-- Smooth everywhere. -/
def Smooth (f : X → Y) : Prop := ∀ x, M.SmoothAt N f x

/-- The differential at `x`, targeting the tangent space at `y`.
Used for `f x = y` to avoid dependent rewrites. -/
def DTo (f : X → Y) (x : X) (y : Y) : M.Tx x →ₗ[ℝ] N.Tx y :=
  (N.dcoord y).symm.toLinearMap ∘ₗ
    (fderiv ℝ (N.coord y ∘ f ∘ M.param x) (M.coord x x)).toLinearMap ∘ₗ
    (M.dcoord x).toLinearMap

/-- The differential. Used for smooth maps. -/
def D (f : X → Y) (x : X) : M.Tx x →ₗ[ℝ] N.Tx (f x) := M.DTo N f x (f x)

/-- A local diffeomorphism at `x`, with local inverse specified. -/
structure LocalIso (f : X → Y) (g : Y → X) (x : X) : Prop extends NearInv f g x where
  smooth : M.SmoothAt N f x
  smooth_inv : N.SmoothAt M g (f x)

/-- A diffeomorphism of open subsets. -/
structure Map (e : OpenPartialHomeomorph X Y) : Prop where
  smooth : ∀ ⦃x⦄, x ∈ e.source → M.SmoothAt N e x
  smooth_inv : ∀ ⦃y⦄, y ∈ e.target → N.SmoothAt M e.symm y

theorem param_coord (x : X) : M.param x (M.coord x x) = x := (M.homeo x).eq

theorem DTo_eq_D (f : X → Y) (x : X) : M.DTo N f x (f x) = M.D N f x := rfl

theorem DTo_room (f : X → E) (x : X) (y : E) :
    M.DTo (Room E) f x y = M.D (Room E) f x := rfl

theorem D_room (f : E → F) (x : E) :
    (Room E).D (Room F) f x = (fderiv ℝ f x).toLinearMap := rfl

theorem D_room_target (f : X → E) (x : X) :
    M.D (Room E) f x =
      (fderiv ℝ (f ∘ M.param x) (M.coord x x)).toLinearMap ∘ₗ (M.dcoord x).toLinearMap := rfl

variable {M N} {P : Stage Z}
variable {f f' : X → Y} {g g' : Y → X} {p : Y → Z} {q : Z → Y}
variable {x : X} {y : Y} {z : Z}

theorem SmoothAt.continuousAt (h : M.SmoothAt N f x) : ContinuousAt f x :=
  h.local'.self_of_nhds.1

theorem SmoothAt.eventually (h : M.SmoothAt N f x) : ∀ᶠ z in 𝓝 x, M.SmoothAt N f z :=
  (eventually_eventually_nhds.mpr h.local').mono fun _ => SmoothAt.mk

theorem SmoothAt.in_coord (h : M.SmoothAt N f x) :
    ContDiffAt ℝ ∞ (N.coord (f x) ∘ f ∘ M.param x) (M.coord x x) :=
  h.local'.self_of_nhds.2

theorem SmoothAt.room_target {a : X → E} (h : M.SmoothAt (Room E) a x) :
    ContDiffAt ℝ ∞ (a ∘ M.param x) (M.coord x x) := h.in_coord

theorem Smooth.continuous (h : M.Smooth N f) : Continuous f :=
  continuous_iff_continuousAt.2 fun x => (h x).continuousAt

theorem Smooth.smoothAt (h : M.Smooth N f) : M.SmoothAt N f x := h x

section Room

variable {a : E → F} {t : E}

theorem smoothAt_room_iff :
    (Room E).SmoothAt (Room F) a t ↔ ∀ᶠ s in 𝓝 t, ContDiffAt ℝ ∞ a s :=
  ⟨fun h => h.local'.mono fun _ hs => hs.2,
   fun h => ⟨h.mono fun _ hs => ⟨hs.continuousAt, hs⟩⟩⟩

theorem SmoothAt.contDiffAt (h : (Room E).SmoothAt (Room F) a t) :
    ContDiffAt ℝ ∞ a t := h.in_coord

theorem SmoothAt.differentiableAt (h : (Room E).SmoothAt (Room F) a t) :
    DifferentiableAt ℝ a t := h.contDiffAt.differentiableAt (by simp)

theorem smooth_room_iff :
    (Room E).Smooth (Room F) a ↔ ContDiff ℝ ∞ a :=
  ⟨fun h => contDiff_iff_contDiffAt.mpr fun s => (h s).contDiffAt,
   fun h _ => smoothAt_room_iff.mpr (.of_forall fun _ => h.contDiffAt)⟩

theorem Smooth.contDiff (h : (Room E).Smooth (Room F) a) :
    ContDiff ℝ ∞ a := smooth_room_iff.mp h

end Room

theorem SmoothAt.congr (h : M.SmoothAt N f x) (he : f =ᶠ[𝓝 x] f') :
    M.SmoothAt N f' x := by
  refine ⟨?_⟩
  filter_upwards [h.eventually, he.eventuallyEq_nhds] with z hz hez
  refine ⟨hz.continuousAt.congr hez, ?_⟩
  rw [← hez.eq_of_nhds]
  apply hz.in_coord.congr_of_eventuallyEq
  exact ((M.homeo z).symm_tendsto.eventually hez.symm).mono fun _ hw => congrArg _ hw

variable (M N) in
theorem DTo_congr (he : f =ᶠ[𝓝 x] f') :
    M.DTo N f x y = M.DTo N f' x y := by
  have hh : N.coord y ∘ f ∘ M.param x =ᶠ[𝓝 (M.coord x x)]
      N.coord y ∘ f' ∘ M.param x :=
    ((M.homeo x).symm_tendsto.eventually he).mono fun _ => congrArg _
  rw [DTo, DTo, hh.fderiv_eq]

variable (M) in
theorem D_congr {a b : X → E} (he : a =ᶠ[𝓝 x] b) :
    M.D (Room E) a x = M.D (Room E) b x :=
  M.DTo_congr (Room E) (y := a x) he

section

variable (M N)

theorem smooth_id : M.Smooth M (fun x => x) := by
  intro x
  refine ⟨.of_forall fun z => ⟨continuousAt_id, ?_⟩⟩
  exact contDiffAt_id.congr_of_eventuallyEq (M.homeo z).right

theorem smoothAt_id : M.SmoothAt M (fun x => x) x := M.smooth_id x

@[simp] theorem D_id (x : X) : M.D M (fun x => x) x = LinearMap.id := by
  change M.DTo M id x x = (LinearMap.id : M.Tx x →ₗ[ℝ] M.Tx x)
  rw [DTo, id_comp, (M.homeo x).right.fderiv_eq, fderiv_id]
  ext v
  exact (M.dcoord x).symm_apply_apply v

theorem smooth_const {c : Y} : M.Smooth N (fun _ => c) :=
  fun _ => ⟨.of_forall fun _ => ⟨continuousAt_const, by
    simp only [Function.comp_def]; exact contDiffAt_const⟩⟩

theorem smoothAt_const {c : Y} : M.SmoothAt N (fun _ => c) x := M.smooth_const N x

@[simp] theorem DTo_const (c : Y) (x : X) (y : Y) : M.DTo N (fun _ => c) x y = 0 := by
  rw [DTo]
  simp [Function.comp_def]

@[simp] theorem D_const (c : Y) (x : X) : M.D N (fun _ => c) x = 0 :=
  M.DTo_const N c x c

end

private theorem comp_germ (hf : M.SmoothAt N f x) (p : Y → Z) (P : Stage Z) :
    P.coord (p (f x)) ∘ (fun x => p (f x)) ∘ M.param x =ᶠ[𝓝 (M.coord x x)]
      (P.coord (p (f x)) ∘ p ∘ N.param (f x)) ∘
      (N.coord (f x) ∘ f ∘ M.param x) :=
  ((hf.continuousAt.tendsto.comp (M.homeo x).symm_tendsto).eventually
    (N.homeo (f x)).left).mono fun _ h => (congrArg (P.coord _ ∘ p) h).symm

theorem SmoothAt.trans (hf : M.SmoothAt N f x) (hp : N.SmoothAt P p (f x)) :
    M.SmoothAt P (fun x => p (f x)) x := by
  refine ⟨?_⟩
  filter_upwards [hf.eventually, hf.continuousAt.eventually hp.eventually] with a hfa hpa
  refine ⟨hpa.continuousAt.comp hfa.continuousAt, ?_⟩
  apply ContDiffAt.congr_of_eventuallyEq _ (comp_germ hfa p P)
  refine ContDiffAt.comp _ ?_ hfa.in_coord
  simpa only [Function.comp_apply, M.param_coord] using hpa.in_coord

theorem Smooth.trans (hf : M.Smooth N f) (hp : N.Smooth P p) :
    M.Smooth P (fun x => p (f x)) :=
  fun x => (hf x).trans (hp _)

theorem SmoothAt.D_trans (hf : M.SmoothAt N f x) (hp : N.SmoothAt P p (f x)) :
    M.D P (fun x => p (f x)) x = N.D P p (f x) ∘ₗ M.D N f x := by
  unfold D DTo
  rw [(comp_germ hf p P).fderiv_eq,
    fderiv_comp _ _ (hf.in_coord.differentiableAt (by simp))]
  · rw [comp_apply, comp_apply, M.param_coord]
    ext v
    simp
  · rw [comp_apply, comp_apply, M.param_coord]
    exact hp.in_coord.differentiableAt (by simp)

theorem SmoothAt.trans_of_eq (hf : M.SmoothAt N f x) (hp : N.SmoothAt P p y)
    (he : f x = y) : M.SmoothAt P (fun x => p (f x)) x :=
  hf.trans (he.symm ▸ hp)

theorem SmoothAt.DTo_trans (hf : M.SmoothAt N f x) (hp : N.SmoothAt P p y)
    (hfx : f x = y) (hpy : p y = z) :
    M.DTo P (fun x => p (f x)) x z = N.DTo P p y z ∘ₗ M.DTo N f x y := by
  subst z y
  exact hf.D_trans hp

namespace LocalIso

theorem homeo (h : M.LocalIso N f g x) : LocalHomeo f g x :=
  ⟨h.toNearInv, h.smooth.eventually.mono (fun _ => SmoothAt.continuousAt),
    h.smooth_inv.eventually.mono fun _ => SmoothAt.continuousAt⟩

theorem continuousAt (h : M.LocalIso N f g x) : ContinuousAt f x := h.smooth.continuousAt

theorem symm (h : M.LocalIso N f g x) : N.LocalIso M g f (f x) :=
  ⟨h.toNearInv.symm, h.smooth_inv, by rw [h.eq]; exact h.smooth⟩

theorem eventually (h : M.LocalIso N f g x) : ∀ᶠ z in 𝓝 x, M.LocalIso N f g z := by
  filter_upwards [h.homeo.eventually, h.smooth.eventually,
    h.continuousAt.eventually h.smooth_inv.eventually]
    with _ h1 h2 h3 using ⟨h1.toNearInv, h2, h3⟩

theorem congr (h : M.LocalIso N f g x) (hf : f =ᶠ[𝓝 x] f') (hg : g =ᶠ[𝓝 (f x)] g') :
    M.LocalIso N f' g' x :=
  ⟨(h.homeo.congr hf hg).toNearInv, h.smooth.congr hf,
    by rw [← hf.eq_of_nhds]; exact h.smooth_inv.congr hg⟩

variable (M) in
theorem refl (x : X) : M.LocalIso M (fun x => x) (fun x => x) x :=
  ⟨⟨Eventually.of_forall fun _ => rfl, Eventually.of_forall fun _ => rfl⟩,
   M.smoothAt_id, M.smoothAt_id⟩

theorem trans (h : M.LocalIso N f g x) (k : N.LocalIso P p q (f x)) :
    M.LocalIso P (fun x => p (f x)) (fun z => g (q z)) x :=
  ⟨(h.homeo.trans k.homeo).toNearInv, h.smooth.trans k.smooth,
   k.smooth_inv.trans_of_eq h.smooth_inv k.eq⟩

theorem DTo_left (h : M.LocalIso N f g x) (he : f x = y) :
    N.DTo M g y x ∘ₗ M.DTo N f x y = LinearMap.id := by
  subst y
  have h1 := h.smooth.DTo_trans h.smooth_inv rfl h.eq
  have h2 : (fun x => g (f x)) =ᶠ[𝓝 x] (fun x => x) := h.left
  rw [← h1, M.DTo_congr M h2]
  exact M.D_id x

theorem DTo_right (h : M.LocalIso N f g x) (he : f x = y) :
    M.DTo N f x y ∘ₗ N.DTo M g y x = LinearMap.id := by
  subst y
  exact h.symm.DTo_left h.eq

def equivTo (h : M.LocalIso N f g x) (he : f x = y) : M.Tx x ≃ₗ[ℝ] N.Tx y :=
  _root_.LinearEquiv.ofLinearMap (M.DTo N f x y) (N.DTo M g y x)
    (h.DTo_right he) (h.DTo_left he)

def equiv (h : M.LocalIso N f g x) : M.Tx x ≃ₗ[ℝ] N.Tx (f x) :=
  h.equivTo rfl

theorem bijective (h : M.LocalIso N f g x) : Bijective (M.D N f x) :=
  h.equiv.bijective

theorem dim_eq (h : M.LocalIso N f g x) : M.dim x = N.dim (f x) :=
  h.equiv.finrank_eq

/-- To test smoothness at the image point, precompose with a local diffeomorphism. -/
theorem smoothAt_iff (h : M.LocalIso N f g x) :
    N.SmoothAt P p (f x) ↔ M.SmoothAt P (fun x => p (f x)) x :=
  ⟨h.smooth.trans, fun hp =>
    (h.smooth_inv.trans_of_eq hp h.eq).congr (h.right.mono fun _ => congrArg p)⟩

/-- To test smoothness of a continuous-at map, postcompose with a local
diffeomorphism. -/
theorem smoothAt_iff_post (h : N.LocalIso P p q (f x)) (hf : ContinuousAt f x) :
    M.SmoothAt N f x ↔ M.SmoothAt P (fun x => p (f x)) x :=
  ⟨(·.trans h.smooth), fun hp =>
    (hp.trans h.smooth_inv).congr (hf.eventually h.left)⟩

theorem exists_map_sub (h : M.LocalIso N f g x) {s : Set X} {t : Set Y}
    (hs : s ∈ 𝓝 x) (ht : t ∈ 𝓝 (f x)) :
    ∃ e : OpenPartialHomeomorph X Y, x ∈ e.source ∧ M.Map N e ∧
      f = ⇑e ∧ g = ⇑e.symm ∧ e.source ⊆ s ∧ e.target ⊆ t := by
  obtain ⟨e, hx, rfl, rfl, hs, ht⟩ := h.homeo.exists_sub
    (inter_mem hs h.smooth.eventually) (inter_mem ht h.smooth_inv.eventually)
  exact ⟨e, hx, ⟨fun _ h => (hs h).2, fun _ h => (ht h).2⟩, rfl, rfl,
    hs.trans inter_subset_left, ht.trans inter_subset_left⟩

theorem exists_map (h : M.LocalIso N f g x) :
    ∃ e : OpenPartialHomeomorph X Y, x ∈ e.source ∧ M.Map N e ∧
      f = ⇑e ∧ g = ⇑e.symm := by
  obtain ⟨e, hx, he, rfl, rfl, -⟩ := h.exists_map_sub univ_mem univ_mem
  exact ⟨e, hx, he, rfl, rfl⟩

end LocalIso

namespace Map

variable {e : OpenPartialHomeomorph X Y}

theorem symm (h : M.Map N e) : N.Map M e.symm :=
  ⟨h.smooth_inv, h.smooth⟩

theorem localIso (h : M.Map N e) (hx : x ∈ e.source) : M.LocalIso N e e.symm x :=
  ⟨(LocalHomeo.of_openPartialHomeomorph e hx).toNearInv,
    h.smooth hx, h.smooth_inv (e.map_source hx)⟩

variable (M) in
theorem refl : M.Map M (.refl X) :=
  ⟨fun _ _ => M.smoothAt_id, fun _ _ => M.smoothAt_id⟩

theorem trans (h : M.Map N e) {e' : OpenPartialHomeomorph Y Z} (k : N.Map P e') :
    M.Map P (e.trans e') :=
  ⟨fun _ hx => (h.smooth hx.1).trans (k.smooth hx.2),
   fun _ hy => (k.smooth_inv hy.1).trans (h.smooth_inv hy.2)⟩

theorem restr (h : M.Map N e) (s : Set X) : M.Map N (e.restr s) :=
  ⟨fun _ hx => h.smooth hx.1, fun _ hy => h.smooth_inv hy.1⟩

end Map

variable (M)

/-- The chosen coordinates at `x` are a smooth chart. -/
theorem chart (x : X) :
    M.LocalIso (Room (M.Model x)) (M.coord x) (M.param x) x := by
  refine ⟨(M.homeo x).toNearInv, ⟨?_⟩, ⟨?_⟩⟩
  · filter_upwards [(M.homeo x).cont, M.transition x] with a h1 h2
    exact ⟨h1, h2.1⟩
  · filter_upwards [(M.homeo x).cont_inv, (M.homeo x).right,
      (M.homeo x).symm_tendsto.eventually (M.transition x)]
      with a h1 h2 h3
    refine ⟨h1, ?_⟩
    change ContDiffAt ℝ ∞ (M.coord (M.param x a) ∘ M.param x) a
    have h := h3.2
    rwa [show M.coord x (M.param x a) = a from h2] at h

theorem D_coord (x : X) :
    M.D (Room (M.Model x)) (M.coord x) x = (M.dcoord x).toLinearMap := by
  rw [D_room_target, (M.homeo x).right.fderiv_eq, fderiv_id]
  rfl

theorem DTo_param (x : X) :
    (Room (M.Model x)).DTo M (M.param x) (M.coord x x) x =
      (M.dcoord x).symm.toLinearMap := by
  change (M.dcoord x).symm.toLinearMap ∘ₗ
    (fderiv ℝ (M.coord x ∘ M.param x) (M.coord x x)).toLinearMap = _
  rw [(M.homeo x).right.fderiv_eq, fderiv_id]
  rfl

theorem eventually_dim (x : X) : ∀ᶠ y in 𝓝 x, M.dim y = M.dim x :=
  (M.chart x).eventually.mono fun _ h =>
    h.dim_eq.trans (M.finrank_model x)

theorem smooth_clm (a : E →L[ℝ] F) :
    (Room E).Smooth (Room F) a :=
  smooth_room_iff.mpr a.contDiff

theorem D_clm (a : E →L[ℝ] F) (x : E) :
    (Room E).D (Room F) a x = a.toLinearMap := by
  rw [D_room, a.fderiv]

theorem smooth_linear (a : E →ₗ[ℝ] F) :
    (Room E).Smooth (Room F) a :=
  smooth_clm (a.toContinuousLinearMap)

theorem D_linear (a : E →ₗ[ℝ] F) (x : E) :
    (Room E).D (Room F) a x = a :=
  D_clm a.toContinuousLinearMap x

theorem LocalIso.linear (a : E ≃ₗ[ℝ] F) (x : E) :
    (Room E).LocalIso (Room F) a a.symm x :=
  ⟨⟨Eventually.of_forall (fun _ => a.symm_apply_apply _),
     Eventually.of_forall (fun _ => a.apply_symm_apply _)⟩,
   smooth_linear a.toLinearMap x,
   smooth_linear a.symm.toLinearMap _⟩

theorem LocalIso.translate (c x : E) :
    (Room E).LocalIso (Room E) (fun y => y + c) (fun y => y - c) x :=
  ⟨⟨Eventually.of_forall (fun _ => add_sub_cancel_right _ _),
     Eventually.of_forall (fun _ => sub_add_cancel _ _)⟩,
   smooth_room_iff.mpr (contDiff_id.add contDiff_const) x,
   smooth_room_iff.mpr (contDiff_id.sub contDiff_const) _⟩

theorem D_translate (c x : E) :
    (Room E).D (Room E) (fun y => y + c) x = LinearMap.id := by
  simp [D_room]

/-- Existence of a chart with specified value and differential. -/
theorem exists_chart_D (x : X) (a : M.Tx x ≃ₗ[ℝ] E) (y : E) :
    ∃ f g, M.LocalIso (Room E) f g x ∧ f x = y ∧ M.D (Room E) f x = a.toLinearMap := by
  let b := (M.dcoord x).symm.trans a
  let c := y - b (M.coord x x)
  have h := M.chart x
  have k := LocalIso.linear b (M.coord x x)
  have l := LocalIso.translate c (b (M.coord x x))
  refine ⟨_, _, (h.trans k).trans l, add_sub_cancel _ _, ?_⟩
  have db : (Room (M.Model x)).D (Room E) b (M.coord x x) = b.toLinearMap :=
    D_linear b.toLinearMap _
  rw [(h.trans k).smooth.D_trans l.smooth, h.smooth.D_trans k.smooth,
    D_translate, db, M.D_coord]
  ext v
  change a ((M.dcoord x).symm (M.dcoord x v)) = a v
  rw [LinearEquiv.symm_apply_apply]

theorem exists_chart_of_dim (x : X) (y : E) (he : M.dim x = Module.finrank ℝ E) :
    ∃ f g, M.LocalIso (Room E) f g x ∧ f x = y := by
  obtain ⟨f, g, h1, h2, -⟩ := M.exists_chart_D x (LinearEquiv.ofFinrankEq _ _ he) y
  exact ⟨f, g, h1, h2⟩

theorem exists_chart (x : X) :
    ∃ f g, M.LocalIso (Room (Fin (M.dim x) → ℝ)) f g x ∧ f x = 0 :=
  M.exists_chart_of_dim x 0 (Module.finrank_fin_fun ℝ).symm

end Stage

export Stage (SmoothAt)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
