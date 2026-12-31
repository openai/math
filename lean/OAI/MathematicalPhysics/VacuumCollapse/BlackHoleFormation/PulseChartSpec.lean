module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.News.NewsPowerAPI
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.SNews.NewsSpace
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Mode
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Faint

/-!
# Coordinates at fixed observations

`NewsBook` describes charts used for the two experiments of *Phase changes
at fixed observations*. It also gives straight-segment charts (full
Schwartz-open, readings constant along each (b, y)-page).

Given nominal pulse families for the experiments, we can obtain these charts:
see interface `Pulse.NewsBookAPI` at the end.

The chart works uniformly over an entire block K in (b, y). The chart
parameters will be (h, (b, y)) where h varies in a closed subspace E of
Schwartz space. Later we can further restrict them, e.g. h to an affine
slice for each nearby reading vector.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation

set_option autoImplicit false

@[expose] public section
noncomputable section
open SmoothBranching

open Set Filter
open scoped ContDiff Topology

open Pulse SNews
open scoped Matrix.Norms.Elementwise

section

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]

structure NewsMapOn (f : SNews × P → SNews) (A : Set (SNews × P)) : Prop where
  continuousOn : ContinuousOn f A
  plots {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
      {D : Set X} {h : X → SNews} {z : X → P} :
    IsOpen D → PlotOn h D → ContDiffOn ℝ ∞ z D → (∀ x ∈ D, (h x, z x) ∈ A) →
    PlotOn (fun x => f (h x, z x)) D

structure NewsBackOn (g : SNews → SNews × P) (A : Set SNews) : Prop where
  continuousOn : ContinuousOn g A
  plots {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
      {D : Set X} {n : X → SNews} :
    IsOpen D → PlotOn n D → MapsTo n D A →
    PlotOn (fun x => (g (n x)).1) D ∧ ContDiffOn ℝ ∞ (fun x => (g (n x)).2) D

/-- Smooth parametrization of a relatively open subset of Y with coordinates
ranging over D (typically open in some affine subspace). Both directions
are continuous and smooth, even on ambient neighborhoods.

We use convenient smoothness: preservation of smooth finite-dimensional
plots (in particular smooth curves), see `SNews.PlotOn`.
-/
structure NewsCoordinates (f : SNews × P → SNews) (D : Set (SNews × P))
    (Y : Set SNews) : Prop where
  maps : MapsTo f D Y
  smooth : ∃ A, IsOpen A ∧ D ⊆ A ∧ NewsMapOn f A
  inverse : ∃ g A, LeftInvOn g f D ∧ IsOpen A ∧ MapsTo f D A ∧ NewsBackOn g A
  relativelyOpen : IsOpen ((↑) ⁻¹' (f '' D) : Set Y)

lemma NewsCoordinates.restrict {f : SNews × P → SNews} {D D'} {Y Y'}
    (h : NewsCoordinates f D Y) (hY : Y' ⊆ Y) (hD : D' = D ∩ f ⁻¹' Y') :
    NewsCoordinates f D' Y' := by
  subst D'
  obtain ⟨A, op, sub, sm⟩ := h.smooth
  obtain ⟨g, B, hg, ob, hm, sb⟩ := h.inverse
  refine ⟨fun _ hx => hx.2, ⟨A, op, inter_subset_left.trans sub, sm⟩,
    ⟨g, B, fun _ hx => hg hx.1, ob, fun _ hx => hm hx.1, sb⟩, ?_⟩
  rw [image_inter_preimage, preimage_inter, Subtype.coe_preimage_self, inter_univ]
  exact h.relativelyOpen.preimage (continuous_inclusion hY)

lemma NewsCoordinates.injOn {f : SNews × P → SNews} {D} {Y}
    (h : NewsCoordinates f D Y) : InjOn f D :=
  let ⟨_, _, hg, _⟩ := h.inverse
  hg.injOn

lemma NewsMapOn.mono {f : SNews × P → SNews} {A A'} (h : NewsMapOn f A)
    (hs : A' ⊆ A) : NewsMapOn f A' :=
  ⟨h.continuousOn.mono hs, fun ho hh hz hm => h.plots ho hh hz (fun _ hx => hs (hm _ hx))⟩

end

/-- Coordinates: a small Schwartz news h in the subspace E, plus the
finite parameters z = (b, y). -/
structure NewsBook where
  E : Submodule ℝ SNews
  f : SNews → Param → SNews

namespace NewsBook

variable (C : NewsBook) (mode : Mode)

/-- Allowed perturbation parameters in the experiment. In straight mode
it is convenient to allow all small h even if uniqueness is lost. -/
def work : Submodule ℝ SNews :=
  match mode with
  | .line => ⊤
  | .curve => C.E

lemma le_work : C.E ≤ C.work mode := by
  cases mode
  · exact le_top
  · exact le_rfl

def base : Param → News := fun z => (C.f 0 z).val

/-- Space charted. Compare `NewsBook.Valid.fibers` below for the charts
where the linear measurements are fixed too. -/
def target : Set SNews :=
  match mode with
  | .line => univ
  | .curve => {n | n.val.memory = (C.base 0).memory ∧ n.val.energy = (C.base 0).energy}

/-- Possible increments before imposing an angular-energy constraint. -/
def admissible : Set SNews := {n | mode = .curve → n.val.memory = 0}

/-- Chart laws. Here K is a parameter set in (b, y), U a neighborhood
in Schwartz space for h (sets needn't be open as we can restrict later).
Point 0 is used to specify reference values, so typically in both sets initially.
-/
structure Valid {q : ℕ} (T : SNews →L[ℝ] V q) (K : Set Param) (U : Set SNews) : Prop
    extends NewsMapOn (Function.uncurry C.f) (U ×ˢ univ) where
  closed : IsClosed (C.E : Set SNews)
  family : PulseFamily univ C.base
  line : mode = .line → NewsChart K C.base
  translate : mode = .line → ∀ h z, C.f h z = C.f 0 z + h
  codim : mode = .line → Nonempty ((SNews ⧸ C.E) ≃ₗ[ℝ] Param)
  admissible : (C.E : Set SNews) ⊆ NewsBook.admissible mode
  reading : ∀ h ∈ U, ∀ z ∈ K, T (C.f h z) = T (C.f 0 0) + T h
  memory : ∀ h ∈ U, ∀ z ∈ K,
    (C.f h z).val.memory = (C.base 0).memory + h.val.memory
  energy : mode = .curve → ∀ h ∈ U, h ∈ C.E → ∀ z ∈ K,
    (C.f h z).val.energy = (C.base 0).energy
  charts : ∀ K' ⊆ K, IsOpen K' → ∀ U' ⊆ U, IsOpen U' →
    NewsCoordinates (Function.uncurry C.f) ((U' ∩ C.E) ×ˢ K') (C.target mode)
  lift : ∃ (L : V q →L[ℝ] SNews) (R : ℝ), ∀ δ ∈ T '' (NewsBook.admissible mode),
    L δ ∈ C.E ∧ T (L δ) = δ ∧
       (L δ ∈ U → ∀ z ∈ K, ∀ p, R ≤ |p 0| → (C.f (L δ) z).val p = 0)

variable {C mode} {q : ℕ} {T : SNews →L[ℝ] V q} {K K' : Set Param} {U U' : Set SNews}

lemma Valid.mono (h : C.Valid mode T K U) (hK : K' ⊆ K) (hU : U' ⊆ U) :
    C.Valid mode T K' U' :=
  { h with
    toNewsMapOn := h.toNewsMapOn.mono (prod_mono hU Subset.rfl)
    line := fun hm => (h.line hm).mono hK
    reading := fun _ hw _ hz => h.reading _ (hU hw) _ (hK hz)
    memory := fun _ hw _ hz => h.memory _ (hU hw) _ (hK hz)
    energy := fun hm _ hw he _ hz => h.energy hm _ (hU hw) he _ (hK hz)
    charts := fun _ sk ok _ su => h.charts _ (sk.trans hK) ok _ (su.trans hU)
    lift := by
      obtain ⟨L, R, hL⟩ := h.lift
      refine ⟨L, R, fun _ hδ => ?_⟩
      obtain ⟨he, ht, hc⟩ := hL _ hδ
      exact ⟨he, ht, fun hw _ hz => hc (hU hw) _ (hK hz)⟩ }

/-- Charts before fixing the linear measurements. In straight mode these
are the required open coordinates in Schwartz space. -/
theorem Valid.coordinates (h : C.Valid mode T K U) (hK : IsOpen K) (hU : IsOpen U) :
    NewsCoordinates (Function.uncurry C.f) ((U ∩ C.E) ×ˢ K) (C.target mode) :=
  h.charts K Subset.rfl hK U Subset.rfl hU

/-- Charts at fixed linear readings. δ is the change in readings;
we get the entire neighborhood relative to the admissible affine space.

In straight mode this exhibits an open set of readings in im T even
restricting to compact pulses (`admissible .line` = all SNews). In curved
mode we have coordinates for the joint level sets of energy, memory and
readings. As written, we center h at a new origin h₀ (depending on δ):
the "s" of the theorem is h − h₀ in a neighborhood of zero in H.
The window for compact support at s=0 is uniform.
-/
theorem Valid.fibers (h : C.Valid mode T K U) (hK : IsOpen K)
    (hU : IsOpen U) (h0 : 0 ∈ U) :
    ∃ (H : Submodule ℝ SNews) (_ : H ≤ C.E) (_ : IsClosed (H : Set SNews)) (R : ℝ),
      ∀ᶠ δ in 𝓝 (0 : V q), δ ∈ T '' (NewsBook.admissible mode) →
        ∃ h₀ ∈ U ∩ C.E,
          T h₀ = δ ∧ (δ = 0 → h₀ = 0) ∧
          (∀ z ∈ K, ∀ p, R ≤ |p 0| → (C.f h₀ z).val p = 0) ∧
          NewsCoordinates (Function.uncurry C.f)
            ((U ∩ {s | s - h₀ ∈ H}) ×ˢ K)
            (C.target mode ∩ {n | T n = T (C.f 0 0) + δ}) := by
  obtain ⟨L, R, hL⟩ := h.lift
  refine ⟨C.E ⊓ T.ker, inf_le_left, h.closed.inter T.isClosed_ker, R, ?_⟩
  filter_upwards [L.continuous.continuousAt (hU.mem_nhds (by rwa [map_zero]))] with δ hu ha
  obtain ⟨he, ht, hc⟩ := hL _ ha
  have c := h.coordinates hK hU
  refine ⟨L δ, ⟨hu, he⟩, ht, (by rintro rfl; exact map_zero L), hc hu,
    c.restrict inter_subset_left ?_⟩
  have equiv (s : SNews) :
      s - L δ ∈ C.E ⊓ T.ker ↔ s ∈ C.E ∧ T s = δ := by
    have es : s - L δ ∈ C.E ↔ s ∈ C.E :=
      ⟨fun h' => sub_add_cancel s (L δ) ▸ C.E.add_mem h' he, fun h' => C.E.sub_mem h' he⟩
    rw [Submodule.mem_inf, es]
    change _ ∧ T (s - L δ) = 0 ↔ _
    rw [map_sub, ht, sub_eq_zero]
  ext ⟨s, z⟩
  constructor
  · rintro ⟨⟨us, es⟩, kz⟩
    obtain ⟨es, ts⟩ := (equiv s).mp es
    have hsz : (s, z) ∈ (U ∩ C.E) ×ˢ K := ⟨⟨us, es⟩, kz⟩
    exact ⟨hsz, c.maps hsz, (h.reading _ us _ kz).trans (by rw [ts])⟩
  · rintro ⟨⟨⟨us, es⟩, kz⟩, -, ts⟩
    exact ⟨⟨us, (equiv s).mpr ⟨es, add_left_cancel ((h.reading _ us _ kz).symm.trans ts)⟩⟩, kz⟩

/-- Nonlinear correction, used in realizing a book. -/
def bump (C : NewsBook) (h : SNews) (z : Param) : News :=
  (C.f h z).val - (C.base z + h.val)

@[simp] lemma bump_zero (C : NewsBook) : C.bump 0 = 0 := by funext z; simp [bump, base]

end NewsBook

namespace Pulse

/-- Augmentation of a family n to a book, at arbitrarily small cost.
Roughly, cost will go to zero along a sequence in the `Faint` predicate.
Also records the exact energy update on the sky.
-/
structure Augments (mode : Mode) {q : ℕ} (T : SNews →L[ℝ] V q)
    (n : Param → SNews) (a : ℝ) (c : V 3 → ℝ) (C : NewsBook) (U : Set SNews) : Prop
    extends C.Valid mode T params U where
  isOpen : IsOpen U
  zero : 0 ∈ U
  base_memory (z) : (C.base z).memory = (n z).val.memory
  base_energy :
    ∃ g : ℝ → ℝ, mode.Slope g ∧ (∀ b ∈ Icc (-2) 2, 0 ≤ g b) ∧
      ∀ z ∈ params, ∀ N ∈ News.sky,
        (C.base z).energy N = (n z).val.energy N + c N * g z.1
  bump_family : ∀ h ∈ U, PulseFamily univ (C.bump h)
  confined : ∃ b : ℝ, ∀ h ∈ U, ∀ z p, p 0 ∉ Icc b a → C.bump h z p = 0
  faint : ∀ h ∈ U, ∀ s, Tendsto s atTop (𝓝 h) →
    Faint a (fun i => C.bump (s i) - C.bump h)

/-- Interface for obtaining charts. Given a center with the right
measurement constraints, add tiny markers compatible with those constraints
to obtain smooth charts over whole parameter blocks. The nonlinear
correction stays late (`time ≤ a`, i.e. `v ≥ -a`) and tends smoothly to zero.
-/
class NewsBookAPI : Prop where
  augment (mode : Mode) {q : ℕ} (T : SNews →L[ℝ] V q) (n : Param → SNews)
    (family : PulseFamily univ (fun z => (n z).val))
    (reading : ∀ z ∈ params, T (n z) = T (n 0))
    (memory : ∀ z ∈ params, (n z).val.memory = (n 0).val.memory)
    (energy : mode = .curve → ∀ z ∈ params, (n z).val.energy = (n 0).val.energy)
    (line : mode = .line → StrengthAffine params (fun z => (n z).val))
    (a : ℝ) (c : V 3 → ℝ)
    (hc : ∀ N ∈ News.sky, ContDiffAt ℝ ∞ c N)
    (hp : ∀ N ∈ News.sky, 0 < c N) :
    ∃ C : ℕ → NewsBook,
      Faint a (fun i z => (C i).base z - (n z).val) ∧
      ∀ i, ∃ U, Augments mode T n a c (C i) U

end Pulse

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation
