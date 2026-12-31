module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CausalDev
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorPush
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorEinstein
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.GlueTrueSmooth
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorSpaceIso
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorCone
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorSignatureTopology
import OAI.MathematicalPhysics.VacuumCollapse.Extensions.Matrix
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorPathIso

/-!
# Gluing tabs

We carry a single ambient space with metric and conformal factor.
Closed cores for the construction are inside such *tabs*, with two-sided
margins, so that we only ever glue open sets (no boundary/corner calculus).
This file gives the API for gluing, particularly along spacelike surfaces
in the physical region (`SpliceAPI`), and re-charting to expose smoothness
of the resulting metric.

See particularly Za5, Am2.1–2 of the manuscript.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Glue

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open scoped VacuumCollapse.Extensions.Matrix

open Filter Set
open scoped Topology ContDiff Matrix.Norms.Elementwise
sb_fix_matrix

structure Tab where
  N : Mfd 4
  h : Lor N
  Ω : N → ℝ

namespace Tab

variable (X Y : Tab)

def Region (U : Set X.N) : Set X.N :=
  {x ∈ U | 0 < X.Ω x}

/-- Physical metric where Ω is positive, otherwise just h. -/
def g : Lor X.N :=
  ⟨fun x => (X.h.cone x).scale (if 0 < X.Ω x then (X.Ω x ^ 2)⁻¹ else 1)⟩

/-- Working properties at metric order k.
Atlas order k+1 globally; potentially low regularity h, Ω.
-/
structure Ok (Λ : ℝ) (k : ℕ∞ω) (U : Set X.N) : Prop where
  min : 30 ≤ k
  max : k ≤ ∞
  reg : Reg X.N (k+1)
  isOpen : IsOpen U
  good : X.h.GoodOn U
  push : X.h.PushOn U
  cd : ∀ x ∈ U, CdAt X.N line 2 X.Ω x
  einstein : X.g.Einstein Λ k (X.Region U)

/-- Closed core with two-sided margins. -/
def Margin (Λ : ℝ) (k : ℕ∞ω) (K : Set X.N) : Prop :=
  ∃ U, X.Ok Λ k U ∧ K ⊆ U ∧ closure K ∩ U ⊆ K

/-- One tab copied into another on an open set. -/
structure Copy (k : ℕ∞ω) (e : OpenPartialHomeomorph X.N Y.N) : Prop where
  iso : X.h.IsoEmb Y.h k e.source e.target e
  omega : ∀ x ∈ e.source, Y.Ω (e x) = X.Ω x

/-- A copy including a specified core and keeping that core closed. -/
structure Patch (k : ℕ∞ω) (K : Set X.N) (e : OpenPartialHomeomorph X.N Y.N) : Prop
    extends X.Copy Y k e where
  source : K ⊆ e.source
  closed : IsClosed (e '' K)

/-- A closed seam in K, on a spacelike surface marked by labels z ∈ A.
We ask for a closed embedding, expressed via closure (`proper` + `inj`).
An open neighborhood of A needn't map into K.
-/
structure Surface (K : Set X.N) (m : V 3 → X.N) (A : Set (V 3)) : Prop where
  maps : MapsTo m A K
  cd : ∀ z ∈ A, CdAt (flat 3) X.N 1 m z
  space : ∀ z ∈ A, (X.h.first (flat 3) m z).PosDef
  proper : ∀ x ∈ K, ∀ S : Set (V 3),
    x ∈ closure (m '' (A ∩ S)) → ∃ z ∈ A, m z = x ∧ z ∈ closure S
  inj : InjOn m A

/-- Temporal coordinate vanishing along the surface. -/
def Clock (m : V 3 → X.N) (z : V 3) (t : X.N → ℝ) : Prop :=
  X.h.TemporalAt t (m z) ∧ ∀ᶠ w in 𝓝 z, t (m w) = 0

/-- Core locally below the surface at the seam. -/
structure Below (K : Set X.N) (m : V 3 → X.N) (A : Set (V 3)) : Prop
    extends X.Surface K m A where
  clock : ∀ z ∈ A, ∃ t, X.Clock m z t ∧
    ∀ᶠ x in 𝓝 (m z), x ∈ K → t x ≤ 0

/-- Core locally above the surface (strict apart from the seam). -/
structure Above (K : Set X.N) (m : V 3 → X.N) (A : Set (V 3)) : Prop
    extends X.Surface K m A where
  clock : ∀ z ∈ A, ∃ t, X.Clock m z t ∧
    ∀ᶠ x in 𝓝 (m z), x ∈ K → 0 ≤ t x ∧ (t x = 0 → x ∈ m '' A)

/-- Physical Cauchy data at a mark, in the region of trivial conformal factor. -/
structure DataAt (m : V 3 → X.N) (d : Data) (z : V 3) : Prop where
  cd : CdAt (flat 3) X.N 30 m z
  omega : X.Ω =ᶠ[𝓝 (m z)] fun _ => 1
  space : (X.g.first (flat 3) m z).PosDef
  eq : X.g.data m =ᶠ[𝓝 z] d

/-- Exceptional set of a chart to be corrected. -/
def bad (c : OpenPartialHomeomorph X.N (V 4)) (K : Set X.N) : Set X.N :=
  {x ∈ K | ¬ ∃ U, c x ∈ U ∧ (X.g.inChart c).Regular ∞ U}

/-- A smooth correction c' to a chart c, in a new atlas. -/
structure Correction (k : ℕ∞ω) (e : OpenPartialHomeomorph X.N Y.N)
    (K : Set X.N) (c : OpenPartialHomeomorph X.N (V 4))
    (c' : OpenPartialHomeomorph Y.N (V 4)) : Prop
    extends X.Patch Y k univ e where
  target : e.target = univ
  reg : Reg Y.N ∞
  smooth : ∀ y, 0 < Y.Ω y → Y.g.TrueSmooth y → y ∉ e '' (X.bad c K) →
    ∃ U, y ∈ U ∧ Y.g.Regular ∞ U
  chart_wall : ∀ a, IsChart Y.N (k+1) a → (Y.h.inChart a).Regular ∞ a.target →
    CdOn (flat 4) line ∞ (Y.Ω ∘ a.symm) a.target →
    Disjoint a.source (e '' (X.bad c K)) → IsChart Y.N ∞ a
  dom : c'.source = e '' c.source
  chart : IsChart Y.N ∞ c'
  eq : EqOn (c' ∘ e) c K
  germ : ∀ x ∈ K \ X.bad c K, c' ∘ e =ᶠ[𝓝 x] c
  jac : ∀ x ∈ K, jac X.N (flat 4) (c' ∘ e) x = jac X.N (flat 4) c x

end Tab

/-- Result of gluing along spacelike surfaces: two tabs patched into a third,
cores intersecting precisely along the intended seam, markings agreeing as germs. -/
structure Splice (X Y Z : Tab) (k : ℕ∞ω) (K : Set X.N) (L : Set Y.N)
    (m : V 3 → X.N) (n : V 3 → Y.N) (A : Set (V 3))
    (f : OpenPartialHomeomorph X.N Z.N) (g : OpenPartialHomeomorph Y.N Z.N) : Prop where
  left : X.Patch Z k K f
  right : Y.Patch Z k L g
  maps : MapsTo m A K
  match_germ : ∀ z ∈ A, f ∘ m =ᶠ[𝓝 z] g ∘ n
  inter : f '' K ∩ g '' L = (f ∘ m) '' A

class SpliceAPI : Prop where
  /-- Glue with an explicit collar overlap realizing the seam. -/
  stick {X Y : Tab} {K : Set X.N} {L : Set Y.N} {Λ k}
      (hx : X.Margin Λ k K) (hy : Y.Margin Λ k L)
      (hk : K.Nonempty) (hl : L.Nonempty)
      {e : OpenPartialHomeomorph X.N Y.N} (he : X.Copy Y k e)
      {A : Set X.N} (ha : A ⊆ K) (hb : MapsTo e A L) (hs : A ⊆ e.source)
      (ha' : closure A ∩ K ⊆ A) (hb' : closure (e '' A) ∩ L ⊆ e '' A)
      (only : ∀ x ∈ A, ∀ᶠ y in 𝓝 x, y ∈ K → e y ∈ L → y ∈ A) :
    ∃ (Z : Tab) (f : OpenPartialHomeomorph X.N Z.N)
      (g : OpenPartialHomeomorph Y.N Z.N),
      Z.Ok Λ k univ ∧ X.Patch Z k K f ∧ Y.Patch Z k L g ∧
      (∀ x ∈ A, f =ᶠ[𝓝 x] g ∘ e) ∧ f '' K ∩ g '' L = f '' A

  /-- Glue by matching Cauchy data. Allows an exception set where
  a collar overlap is given explicitly instead (e.g., near a wall). -/
  splice_with {X Y : Tab} {K : Set X.N} {L : Set Y.N} {Λ k m n A}
      (hx : X.Margin Λ k K) (hy : Y.Margin Λ k L)
      (hm : X.Below K m A) (hn : Y.Above L n A) (ha : A.Nonempty)
      {e : OpenPartialHomeomorph X.N Y.N} (he : X.Copy Y k e)
      (B : Set (V 3))
      (explicit : ∀ z ∈ A ∩ B, m z ∈ e.source ∧ e ∘ m =ᶠ[𝓝 z] n)
      (data : ∀ z ∈ A \ B, ∃ d, X.DataAt m d z ∧ Y.DataAt n d z) :
    ∃ (Z : Tab), ∃ f g, Z.Ok Λ k univ ∧ Splice X Y Z k K L m n A f g ∧
      ∀ z ∈ A ∩ B, f =ᶠ[𝓝 (m z)] g ∘ e

  /-- Two clocks of the same surface agree on sides. -/
  clock_sign {X : Tab} {m z t t'}
      (ht : X.Clock m z t) (ht' : X.Clock m z t')
      (hm : CdAt (flat 3) X.N 1 m z)
      (hp : (X.h.first (flat 3) m z).PosDef) (hg : (X.h.cone (m z)).Good) :
    ∀ᶠ x in 𝓝 (m z), (t x ≤ 0 ↔ t' x ≤ 0) ∧ (0 ≤ t x ↔ 0 ≤ t' x)

  /-- Smooth atlas correction for a single chart in the physical region. -/
  correct {X : Tab} {Λ k} (hx : X.Ok Λ k univ)
      {c : OpenPartialHomeomorph X.N (V 4)} (hc : IsChart X.N (k+1) c)
      (hp : c.source ⊆ X.Region univ) {K : Set X.N} (hk : IsClosed K)
      (hs : K ⊆ c.source) :
    ∃ (Y : Tab), ∃ e c', Y.Ok Λ k univ ∧ X.Correction Y k e K c c'

/-! ## Basic consequences and transfers -/

attribute [local irreducible] CdWithinAt HasJacWithinAt UniqueJacWithinAt

variable {X Y Z : Tab} {Λ : ℝ} {k : ℕ∞ω} {K U : Set X.N} {L : Set Y.N}

namespace Tab

variable {e : OpenPartialHomeomorph X.N Y.N}

theorem region_univ (X : Tab) : X.Region univ = {x | 0 < X.Ω x} := by
  simp [Region]

theorem g_cone (X : Tab) (x : X.N) :
    X.g.cone x = (X.h.cone x).scale (if 0 < X.Ω x then (X.Ω x ^ 2)⁻¹ else 1) := rfl

theorem same (X : Tab) : X.g.SameCones X.h := by
  refine ⟨rfl, ?_⟩
  funext x v
  apply propext
  unfold Lor.causal
  rw [g_cone, Cone.scale_causal]
  split_ifs with h
  · exact inv_pos.mpr (sq_pos_of_pos h)
  · exact one_pos

theorem conformal {x : X.N} (hx : 0 < X.Ω x) :
    X.h.mat x = X.Ω x ^ 2 • X.g.mat x := by
  unfold Lor.mat
  rw [g_cone, ite_eq_left hx, Cone.scale_g, smul_inv_smul₀ (sq_pos_of_pos hx).ne']

theorem g_eq {x : X.N} (hx : X.Ω x = 1) : X.g.cone x = X.h.cone x := by
  rw [g_cone, hx, ite_eq_left one_pos, one_pow, inv_one, Cone.scale_one]

theorem g_eq_of_one (h : ∀ x, X.Ω x = 1) : X.g = X.h := by
  have he : X.g.cone = X.h.cone := funext fun x => g_eq (h x)
  exact congrArg Lor.mk he

theorem Ok.margin (h : X.Ok Λ k U) (hs : K ⊆ U) (hc : IsClosed K) :
    X.Margin Λ k K :=
  ⟨U, h, hs, inter_subset_left.trans hc.closure_subset⟩

theorem Ok.mono (h : X.Ok Λ k U) {V : Set X.N} (ho : IsOpen V) (hs : V ⊆ U) :
    X.Ok Λ k V where
  min := h.min
  max := h.max
  reg := h.reg
  isOpen := ho
  good := h.good.mono hs
  push := h.push.mono hs
  cd x hx := h.cd x (hs hx)
  einstein := by
    have eq : X.Region V = V ∩ X.Region U := Subset.antisymm
      (fun _ hx => ⟨hx.1, hs hx.1, hx.2⟩) (fun _ hx => ⟨hx.1, hx.2.2⟩)
    rw [eq]
    exact h.einstein.mono (ho.inter h.einstein.isOpen) inter_subset_right

theorem Copy.phys (he : X.Copy Y k e) :
    X.g.IsoEmb Y.g k e.source e.target e where
  isOpen := e.open_source
  mapsTo := he.iso.mapsTo
  cd := he.iso.cd
  cone x hx := by rw [g_cone, g_cone, Cone.pull_scale, he.iso.cone x hx, he.omega x hx]
  det := he.iso.det
  injOn := he.iso.injOn

theorem copy_refl (h : Reg X.N (k+1)) :
    X.Copy X k (OpenPartialHomeomorph.refl _) :=
  ⟨X.h.isoEmb_id isOpen_univ (fun x _ => h x), fun _ _ => rfl⟩

theorem Copy.symm (he : X.Copy Y k e) :
    Y.Copy X k e.symm :=
  ⟨he.iso.toLocalIso.symm, fun _ hy =>
    (he.omega _ (e.map_target hy)).symm.trans (congrArg Y.Ω (e.right_inv hy))⟩

theorem Copy.trans (he : X.Copy Y k e) {f : OpenPartialHomeomorph Y.N Z.N}
    (hf : Y.Copy Z k f) : X.Copy Z k (e.trans f) := by
  let e' := e.trans f
  refine ⟨⟨?_, e'.injOn⟩, fun x hx => (hf.omega _ hx.2).trans (he.omega x hx.1)⟩
  exact (hf.iso.toLocalIso.comp (he.iso.toLocalIso.mono e'.open_source
    inter_subset_left (fun _ hx => hx.2))).maps (fun _ hx => e'.map_source hx)

theorem Copy.restrOpen (he : X.Copy Y k e) (s : Set X.N) (hs : IsOpen s) :
    X.Copy Y k (e.restrOpen s hs) := by
  let e' := e.restrOpen s hs
  exact ⟨⟨he.iso.toLocalIso.mono e'.open_source inter_subset_left
    (fun _ hx => e'.map_source hx), e'.injOn⟩, fun x hx => he.omega x hx.1⟩

/-- Relatively closed subsets of the core have closed images too. -/
theorem Patch.closed_of (he : X.Patch Y k K e) (h : U ⊆ K)
    (hc : closure U ∩ K ⊆ U) : IsClosed (e '' U) := by
  have et : e '' K ⊆ e.target :=
    image_subset_iff.mpr (fun _ hx => e.map_source (he.source hx))
  have eq : e '' U = (e '' K) ∩ e.symm ⁻¹' closure U := by
    apply Subset.antisymm
    · rintro _ ⟨x, hx, rfl⟩
      exact ⟨mem_image_of_mem _ (h hx),
        mem_preimage.mpr ((e.left_inv (he.source (h hx))).symm ▸ subset_closure hx)⟩
    · rintro _ ⟨⟨x, hx, rfl⟩, hx'⟩
      rw [mem_preimage, e.left_inv (he.source hx)] at hx'
      exact mem_image_of_mem _ (hc ⟨hx', hx⟩)
  rw [eq]
  exact (e.symm.continuousOn.mono et).preimage_isClosed_of_isClosed
    he.closed isClosed_closure

theorem Patch.trans (he : X.Patch Y k K e) {f : OpenPartialHomeomorph Y.N Z.N}
    (hf : Y.Patch Z k L f) (hs : e '' K ⊆ L) : X.Patch Z k K (e.trans f) := by
  refine ⟨he.toCopy.trans hf.toCopy, fun _ hx =>
    ⟨he.source hx, hf.source (hs (mem_image_of_mem _ hx))⟩, ?_⟩
  change IsClosed ((f ∘ e) '' K)
  rw [image_comp]
  exact hf.closed_of hs (inter_subset_left.trans he.closed.closure_subset)

variable {m : V 3 → X.N} {d : Data} {z : V 3}

theorem Clock.congr {t} (h : X.Clock m z t)
    {m'} (hm : m' =ᶠ[𝓝 z] m) : X.Clock m' z t :=
  ⟨hm.self_of_nhds.symm ▸ h.1, (hm.and h.2).mono fun _ he => (congrArg t he.1).trans he.2⟩

theorem Clock.map [Lor.PathCalc] {t} (ht : X.Clock m z t)
    (he : X.Copy Y k e) (hz : m z ∈ e.source) (hm : ContinuousAt m z) :
    Y.Clock (e ∘ m) z (t ∘ e.symm) := by
  refine ⟨he.symm.iso.toLocalIso.pull_temporalAt (e.map_source hz)
    ((e.left_inv hz).symm ▸ ht.1), ?_⟩
  filter_upwards [ht.2, hm (e.open_source.mem_nhds hz)] with _ ht' hm'
  rw [Function.comp_apply, Function.comp_apply, e.left_inv hm', ht']

theorem DataAt.one (h : X.DataAt m d z) : X.Ω (m z) = 1 := h.omega.self_of_nhds

theorem DataAt.region (h : X.DataAt m d z) (hz : m z ∈ U) : m z ∈ X.Region U :=
  ⟨hz, h.one.symm ▸ one_pos⟩

section
open SmoothBranching.Extensions
variable [SurfaceAPI]

theorem DataAt.congr (h : X.DataAt m d z)
    {m'} (hm : m' =ᶠ[𝓝 z] m) {d' : Data} (hd : d' =ᶠ[𝓝 z] d) :
    X.DataAt m' d' z where
  cd := h.cd.congr_of_eventuallyEq hm
  omega := hm.self_of_nhds.symm ▸ h.omega
  space := by
    rw [Lor.first_congr (M := flat 3) (g := X.g) (.refl _ _) hm]
    exact h.space
  eq := by
    refine EventuallyEq.trans ?_ (h.eq.trans hd.symm)
    filter_upwards [hm.eventually_nhds] with _ hm'
    unfold Lor.data
    rw [Lor.first_congr (M := flat 3) (g := X.g) (.refl _ _) hm', Lor.dataK_congr (M := flat 3) (g := X.g) (.refl _ _) hm']

theorem DataAt.eventually (h : X.DataAt m d z)
    (hx : X.Ok Λ k U) (hz : m z ∈ U) :
    ∀ᶠ w in 𝓝 z, X.DataAt m d w := by
  have hg := hx.einstein.toRegular.of_le ((by decide : (1:ℕ∞ω) ≤ 30).trans hx.min)
  have hr := hx.reg.of_le (hx.min.trans le_self_add)
  have hc := h.cd.continuousAt
  have ht := (hg.contDiffAt_first (hf := h.cd.of_le (by decide))
    (hx := h.region hz)).continuousAt
  filter_upwards [h.cd.eventually reg_flat hr (by decide),
    ht.eventually h.space.eventually_symm,
    hc (hg.isOpen.mem_nhds (h.region hz)), hc h.omega.eventually_nhds, h.eq.eventually_nhds]
    with _ hcd hp hw ho hd
  exact ⟨hcd, ho, hp ((hg.good _ hw).isSymm.pull _), hd⟩

theorem DataAt.map (h : X.DataAt m d z)
    (he : X.Copy Y k e) (hz : m z ∈ e.source)
    (hx : X.Ok Λ k U) (hu : m z ∈ U) :
    Y.DataAt (e ∘ m) d z := by
  have hi := he.phys.toLocalIso
  have hk : 30 ≤ k+1 := hx.min.trans le_self_add
  have hk₁ := (by decide : (1:ℕ∞ω) ≤ 30).trans hx.min
  have hcd {w} (h : X.DataAt m d w) (hw : m w ∈ e.source) :
      CdAt (flat 3) Y.N 30 (e ∘ m) w :=
    ((hi.cdAt hw).of_le hk).comp (M := flat 3) (N := X.N) (P := Y.N) w h.cd
  have hfirst {w} (h : X.DataAt m d w) (hw : m w ∈ e.source) :
      Y.g.first (flat 3) (e ∘ m) w = X.g.first (flat 3) m w :=
    hi.first_comp (h.cd.of_le (by decide)) hw
  refine ⟨hcd h hz, ?_, by rw [hfirst h hz]; exact h.space, ?_⟩
  · change _ =ᶠ[𝓝 (e (m z))] _
    have hy := e.map_source hz
    have ht := e.symm.continuousAt hy
    rw [ContinuousAt, e.left_inv hz] at ht
    filter_upwards [e.open_target.mem_nhds hy, ht h.omega] with y hy ho
    exact (he.symm.omega y hy).symm.trans ho
  · refine EventuallyEq.trans ?_ h.eq
    have hg := hx.einstein.toRegular.of_le hk₁
    have hind := he.symm.phys.toLocalIso.of_le hk₁
    have hback := hind.mono
      (hind.continuousOn.isOpen_inter_preimage hind.isOpen hg.isOpen)
      inter_subset_left (fun _ hz => hz.2)
    have ev := h.cd.continuousAt (e.open_source.mem_nhds hz)
    filter_upwards [ev, h.eventually hx hu,
      h.cd.continuousAt (hg.isOpen.mem_nhds (h.region hu))] with w hw h hr
    have hmem : (e ∘ m) w ∈ e.symm.source ∩ e.symm ⁻¹' X.Region U :=
      ⟨e.map_source hw, by simpa only [mem_preimage, Function.comp_apply, e.left_inv hw]⟩
    have heq : e.symm ∘ e ∘ m =ᶠ[𝓝 w] m := by
      filter_upwards [h.cd.continuousAt (e.open_source.mem_nhds hw)] with _ hm
      exact e.left_inv hm
    unfold Lor.data
    rw [← hback.dataK_comp hg ((hcd h hw).of_le (by decide)) hmem
        (by rw [hfirst h hw]; exact h.space),
      hfirst h hw, Lor.dataK_congr (M := flat 3) (g := X.g) (.refl _ _) heq]

variable {A : Set (V 3)}

theorem Surface.map (h : X.Surface K m A)
    (he : X.Copy Y k e) (hs : K ⊆ e.source) :
    Y.Surface (e '' K) (e ∘ m) A where
  maps _ hz := mem_image_of_mem _ (h.maps hz)
  cd z hz := (he.iso.cdAt_one (hs (h.maps hz))).comp
    (M := flat 3) (N := X.N) (P := Y.N) z (h.cd z hz)
  space z hz := by
    rw [he.iso.first_comp (h.cd z hz) (hs (h.maps hz))]
    exact h.space z hz
  inj := fun _ hz _ hw heq =>
    h.inj hz hw (e.injOn (hs (h.maps hz)) (hs (h.maps hw)) heq)
  proper := by
    rintro _ ⟨x, hx, rfl⟩ S hc
    have hm := mem_closure_image (e.symm.continuousAt (e.map_source (hs hx))) hc
    rw [e.left_inv (hs hx)] at hm
    have sub : e.symm '' ((e ∘ m) '' (A ∩ S)) ⊆ m '' (A ∩ S) := by
      rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
      rw [Function.comp_apply, e.left_inv (hs (h.maps hz.1))]
      exact mem_image_of_mem _ hz
    obtain ⟨z, hz, rfl, hzS⟩ := h.proper x hx S (closure_mono sub hm)
    exact ⟨z, hz, rfl, hzS⟩

variable [Lor.PathCalc]

theorem Below.map (h : X.Below K m A)
    (he : X.Copy Y k e) (hs : K ⊆ e.source) :
    Y.Below (e '' K) (e ∘ m) A where
  toSurface := h.toSurface.map he hs
  clock z hz := by
    obtain ⟨t, ht, hside⟩ := h.clock z hz
    have hu := hs (h.maps hz)
    refine ⟨_, ht.map he hu (h.cd z hz).continuousAt, ?_⟩
    have hc : Tendsto e.symm (𝓝 ((e ∘ m) z)) (𝓝 (m z)) := by
      have hc := e.symm.continuousAt (e.map_source hu)
      rwa [ContinuousAt, e.left_inv hu] at hc
    filter_upwards [hc.eventually hside]
    rintro _ hy ⟨x, hx, rfl⟩
    rw [e.left_inv (hs hx)] at hy
    rw [Function.comp_apply, e.left_inv (hs hx)]
    exact hy hx

theorem Above.map (h : X.Above K m A)
    (he : X.Copy Y k e) (hs : K ⊆ e.source) :
    Y.Above (e '' K) (e ∘ m) A where
  toSurface := h.toSurface.map he hs
  clock z hz := by
    obtain ⟨t, ht, hside⟩ := h.clock z hz
    have hu := hs (h.maps hz)
    refine ⟨_, ht.map he hu (h.cd z hz).continuousAt, ?_⟩
    have hc : Tendsto e.symm (𝓝 ((e ∘ m) z)) (𝓝 (m z)) := by
      have hc := e.symm.continuousAt (e.map_source hu)
      rwa [ContinuousAt, e.left_inv hu] at hc
    filter_upwards [hc.eventually hside]
    rintro _ hy ⟨x, hx, rfl⟩
    rw [e.left_inv (hs hx)] at hy
    rw [Function.comp_apply, e.left_inv (hs hx)]
    rw [image_comp]
    exact ⟨(hy hx).1, fun heq => mem_image_of_mem _ ((hy hx).2 heq)⟩

end

theorem Surface.localize {A : Set (V 3)} (h : X.Surface K m A)
    {z : V 3} (hz : z ∈ A) {S : Set (V 3)} (hs : S ∈ 𝓝 z) :
    ∀ᶠ x in 𝓝 (m z), ∀ w ∈ A, m w = x → w ∈ S := by
  have hn : m z ∉ closure (m '' (A ∩ Sᶜ)) := by
    intro hc
    obtain ⟨w, hw, he, hc'⟩ := h.proper _ (h.maps hz) _ hc
    obtain rfl := h.inj hw hz he
    exact (mem_closure_iff_frequently.mp hc') (mem_of_superset hs fun _ h h' => h' h)
  filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hn]
  rintro _ hx w hw rfl
  by_contra hw'
  exact hx (subset_closure (mem_image_of_mem m ⟨hw, hw'⟩))

theorem Surface.subset {A B : Set (V 3)} (h : X.Surface K m A)
    (hb : B ⊆ A) (hc : closure B ∩ A ⊆ B) :
    X.Surface K m B where
  maps := h.maps.mono_left hb
  cd _ hz := h.cd _ (hb hz)
  space _ hz := h.space _ (hb hz)
  inj := h.inj.mono hb
  proper x hx S hm := by
    have sub : B ∩ S ⊆ A ∩ (B ∩ S) := fun _ hz => ⟨hb hz.1, hz⟩
    obtain ⟨z, hz, he, hcl⟩ := h.proper x hx _ (closure_mono (image_mono sub) hm)
    exact ⟨z, hc ⟨closure_mono inter_subset_left hcl, hz⟩, he, closure_mono inter_subset_right hcl⟩

theorem Below.subset {A B : Set (V 3)} (h : X.Below K m A)
    (hb : B ⊆ A) (hc : closure B ∩ A ⊆ B) :
    X.Below K m B :=
  ⟨h.toSurface.subset hb hc, fun _ hz => h.clock _ (hb hz)⟩

namespace Correction

variable {c : OpenPartialHomeomorph X.N (V 4)} {c' : OpenPartialHomeomorph Y.N (V 4)}

theorem source_eq (h : X.Correction Y k e K c c') : e.source = univ :=
  eq_univ_of_univ_subset h.source

/-- The corrected chart still exhibits the same cones and metric on the preserved core. -/
theorem cone (h : X.Correction Y k e K c c')
    (hc : IsChart X.N 1 c) {x} (hx : x ∈ K) (hs : x ∈ c.source) :
    (Y.g.inChart c').cone (c x) = (X.g.inChart c).cone (c x) := by
  have hx' : e x ∈ c'.source := by rw [h.dom]; exact mem_image_of_mem _ hs
  have he := h.source (mem_univ x)
  have hu := X.g.isoEmb_chart₁ hc
  have hu' := Y.g.isoEmb_chart₁ (h.chart.of_le (by decide))
  apply (Cone.pull_eq_iff (hu.det x hs)).mp
  rw [hu.cone x hs, ← h.jac x hx, ← h.eq hx,
    jac_comp x (hu'.cdAt_one hx') (h.phys.cdAt_one he),
    Cone.pull_mul, Function.comp_apply, hu'.cone _ hx', h.phys.cone x he]

end Correction

end Tab

variable {m : V 3 → X.N} {n : V 3 → Y.N} {A : Set (V 3)}

theorem Splice.trans {f g} (h : Splice X Y Z k K L m n A f g)
    {Z' : Tab} {S : Set Z.N} {e : OpenPartialHomeomorph Z.N Z'.N}
    (he : Z.Patch Z' k S e) (hs : f '' K ∪ g '' L ⊆ S) :
    Splice X Y Z' k K L m n A (f.trans e) (g.trans e) := by
  have hl := subset_union_left.trans hs
  have hr := subset_union_right.trans hs
  refine ⟨h.left.trans he hl, h.right.trans he hr, h.maps,
    fun _ hz => (h.match_germ _ hz).fun_comp _, ?_⟩
  change (e ∘ f) '' K ∩ (e ∘ g) '' L = (e ∘ (f ∘ m)) '' A
  rw [image_comp, image_comp e g, image_comp e (f ∘ m),
    ← e.injOn.image_inter (hl.trans he.source) (hr.trans he.source), h.inter]

private theorem emptyCopy (x : X.N) (y : Y.N) (k : ℕ∞ω) : ∃ e, X.Copy Y k e := by
  let e : OpenPartialHomeomorph X.N Y.N :=
    { toFun := fun _ => y
      invFun := fun _ => x
      source := ∅
      target := ∅
      map_source' := fun _ h => h.elim
      map_target' := fun _ h => h.elim
      left_inv' := fun _ h => h.elim
      right_inv' := fun _ h => h.elim
      continuousOn_toFun := continuousOn_const
      continuousOn_invFun := continuousOn_const
      open_source := isOpen_empty
      open_target := isOpen_empty }
  exact ⟨e, ⟨⟨e.open_source, fun _ h => h.elim, fun _ h => h.elim,
    fun _ h => h.elim, fun _ h => h.elim⟩, e.injOn⟩, fun _ h => h.elim⟩

/-- Glue along a spacelike surface by matching Cauchy data (as germs),
for tabs containing closed cores lying respectively below and above it. -/
theorem SpliceAPI.splice [SpliceAPI]
    (hx : X.Margin Λ k K) (hy : Y.Margin Λ k L)
    (hm : X.Below K m A) (hn : Y.Above L n A) (ha : A.Nonempty)
    (data : ∀ z ∈ A, ∃ d, X.DataAt m d z ∧ Y.DataAt n d z) :
    ∃ (Z : Tab), ∃ f g, Z.Ok Λ k univ ∧ Splice X Y Z k K L m n A f g := by
  obtain ⟨e, he⟩ := emptyCopy (m 0) (n 0) k
  obtain ⟨Z, f, g, hZ, hs, -⟩ := splice_with hx hy hm hn ha he ∅
    (fun _ hz => hz.2.elim) (fun z hz => data z hz.1)
  exact ⟨Z, f, g, hZ, hs⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Glue
