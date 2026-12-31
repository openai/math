module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.G.DeckBridge
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CEFE.EvolutionAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.PropagateAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CEFE.CartanInitialAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cartan.CapAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Quiet.AxisAPI

import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.G.Deck.Engine
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsMetricBasic

/-!
# Providing decks

Complete the quiet plugging construction for the core families used
in the independence theorem; `DeckAPI` from an anchor.

First study variations in a solved family (a single row), propagating
secant convergence through the construction up to the pole
(`Ticket.shake`; cf. PRS V.C(e)). Besides stability of the evolution
itself, the key is localization: along labelled pairs the only varying
data are encountered at the inner lip, and the only varying driver
is a cutoff of inner lift differences.

Next finish reading the continuously varying geometry on the
compact sets in the output of our PDE argument (carving by closed
inequalities). Then gather the input from the repair bridge, treat
both wings, run the contradiction argument.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.G.Deck

set_option autoImplicit false

noncomputable section

section
open SmoothBranching.Extensions

open Cartan Attach.Door Quiet
open _root_.Set _root_.Filter TopologicalSpace
open scoped Topology _root_.ContDiff Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Normed FastInstances.Elementwise

/-! ## Scores

Bookkeeping for convergence of pairs and divided differences,
with the slope left implicit until needed across a region. -/

section
variable {ι E F G : Type} {a : Ripple ι}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

def Score (a : Ripple ι) (f : Pair → E → F) (x : E) :=
  ∃ d, ∀ᶠ y in 𝓝 x, a.Varies f d y

namespace Score
variable {x : E} {f : Pair → E → F}

lemma fixed (t : SecantStep a.l a.t) {h : E → F}
    (d : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ h y) : Score a (fun _ => h) x :=
  ⟨_, d.mono fun _ => SecantAt.fixed t⟩

lemma congr (s : Score a f x) {f' : Pair → E → F} (h : ∀ᶠ y in 𝓝 x, ∀ i, f i y = f' i y) :
    Score a f' x :=
  let ⟨_, e⟩ := s
  ⟨_, (e.and h.eventually_nhds).mono fun _ ⟨d, h⟩ =>
    d.congr ((tendsto_snd.eventually h).mono fun _ e => e _)
      ((tendsto_snd.eventually h).mono fun _ e => e _) (h.mono fun _ e => e _) .rfl⟩

lemma prodMk {g : Pair → E → G} (s : Score a f x) (t : Score a g x) :
    Score a (fun i y => (f i y, g i y)) x :=
  let ⟨_, e⟩ := s
  let ⟨_, h⟩ := t
  ⟨_, (e.and h).mono fun _ w => w.1.prodMk w.2⟩

lemma pre {x : G} {g : G → E} (s : Score a f (g x))
    (c : ContDiff ℝ ∞ g) : Score a (fun i y => f i (g y)) x :=
  let ⟨_, e⟩ := s
  ⟨_, ((c.continuous.tendsto x).eventually e).mono fun _ w => w.pre c.contDiffAt.tendsCAt⟩

lemma post [CompleteSpace G] {h : F → G} (s : Score a f x)
    (d : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ h (f a.root y)) :
    Score a (fun i y => h (f i y)) x :=
  let ⟨_, e⟩ := s
  ⟨_, (e.and d).mono fun _ w => w.1.post w.2 (by decide) (by decide)⟩

lemma diff (s : Score a f x) : Score a (fun i => fderiv ℝ (f i)) x :=
  let ⟨_, e⟩ := s
  ⟨_, e.mono fun _ w => w.fderiv_right (by decide)⟩

lemma after [CompleteSpace G] {h : F → G} (s : Score a f x)
    (d : ContDiff ℝ ∞ h) : Score a (fun i y => h (f i y)) x :=
  s.post (Eventually.of_forall fun _ => d.contDiffAt)

lemma center (s : Score a f x) : Score a (fun _ => f a.root) x :=
  let ⟨_, e⟩ := s
  fixed e.self_of_nhds.step (e.mono fun _ h => h.base.contDiffAt)

variable [a.l.NeBot]

def jump (a : Ripple ι) (f : Pair → E → F) (y : E) :=
  limUnder a.l fun i => (a.t i)⁻¹ • (f (a.q i) y - f (a.p i) y)

lemma varies (s : Score a f x) : ∀ᶠ y in 𝓝 x, a.Varies f (jump a f) y := by
  obtain ⟨d, h⟩ := s
  have e : d =ᶠ[𝓝 x] jump a f := h.mono fun _ z => z.tendsto_slope.limUnder_eq.symm
  exact (h.and e.eventuallyEq_nhds).mono fun _ z => z.1.congr_lim .rfl z.2

lemma level (h : ∀ᶠ y in 𝓝 x, ∀ i j, f i y = f j y) :
    TendsCAt ∞ a.l (fun i => (a.t i)⁻¹ • (f (a.q i) - f (a.p i))) (jump a f) x := by
  have w : ∀ᶠ y in 𝓝 x, ∀ i, (a.t i)⁻¹ • (f (a.q i) y - f (a.p i) y) = 0 :=
    h.mono fun _ e _ => by rw [e, sub_self, smul_zero]
  have e : jump a f =ᶠ[𝓝 x] fun _ => 0 := w.mono fun _ z =>
    (tendsto_const_nhds.congr (fun i => (z i).symm)).limUnder_eq
  exact tendsCAt_fixed.congr ((tendsto_snd.eventually w).mono fun _ z => (z _).symm) e.symm

end Score
end

/-! ### Lifting through curvature and Cartan slots -/

namespace Score

open Coord
variable {ι : Type} {a : Ripple ι} {g : Pair → V 4 → Mat 4 4} {x : V 4}

lemma partials {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {f : Pair → V 4 → F} (s : Score a f x) : Score a (fun i y j => pd j (f i) y) x := by
  have d : ContDiff ℝ ∞ (fun l : V 4 →L[ℝ] F => fun j => l (Pi.single j 1)) :=
    contDiff_pi.mpr fun _ => contDiff_id.clm_apply contDiff_const
  exact s.diff.after d

def curvature (z : T3 4 × (Fin 4 → T3 4)) : T4 4 :=
  fun i j k l => z.2 k i l j - z.2 l i k j +
    ∑ a, (z.1 i k a * z.1 a l j - z.1 i l a * z.1 a k j)

def lower (z : Mat 4 4 × T4 4) : T4 4 :=
  fun i j k l => ∑ a, z.1 i a * z.2 a j k l

lemma cd_curvature : ContDiff ℝ ∞ curvature := by
  have c : ContDiff ℝ ∞ (fun z : T3 4 × (Fin 4 → T3 4) => z.1) := contDiff_fst
  have d : ContDiff ℝ ∞ (fun z : T3 4 × (Fin 4 → T3 4) => z.2) := contDiff_snd
  simp only [contDiff_pi] at c d ⊢
  exact fun i j k l => ((d k i l j).sub (d l i k j)).add <| ContDiff.sum fun a _ =>
    ((c i k a).mul (c a l j)).sub ((c i l a).mul (c a k j))

lemma cd_lower : ContDiff ℝ ∞ lower := by
  have d : ContDiff ℝ ∞ (fun z : Mat 4 4 × T4 4 => z.2) := contDiff_snd
  simp only [contDiff_pi] at d ⊢
  exact fun i j k l => ContDiff.sum fun a _ => (contDiff_fst.matrix_elem i a).mul (d a j k l)

open CEFE

lemma unit (s : Score a g x) (h : ∀ᶠ y in 𝓝 x, Sliced (g a.root y)) :
    Score a (fun i => makeVac (Match.unitCap (g i))) x := by
  have Γ := (s.prodMk s.partials).post (h := christAlg)
    (h.mono fun _ t => contDiffAt_christAlg t.det_ne)
  have r := (Γ.prodMk Γ.partials).after cd_curvature
  have d := (s.prodMk r).after cd_lower
  have m := s.post (h := sliceCoframe) (h.mono fun _ t => t.contDiffAt_sliceCoframe)
  have u : Score a (fun i => slots (g i)) x :=
    s.prodMk (Γ.prodMk (r.prodMk (m.partials.prodMk d)))
  simp only [Match.unitCap, as_readout]
  exact u.post (h.mono fun _ t => cd_readout t)

lemma gauge [EvolutionAPI] (s : Score a g x)
    (h : ∀ᶠ y in 𝓝 x, Sliced (g a.root y)) :
    Score a (lipGauge fun i => Match.unitCap (g i)) x :=
  (s.unit h).post (h := readGauge) (h.mono fun _ t => cd_readGauge _ (makeVac_timeFrame t))

lemma data {z : V 3} (s : Score a g (tx 0 z))
    (h : ∀ᶠ y in 𝓝 (tx 0 z), Sliced (g a.root y)) :
    Score a (fun i p => (Perturb.trace0 (Match.unitCap (g i)) p).toSplit) z :=
  (((s.unit h).pre (g := tx 0) (contDiff_const.tx contDiff_id)).after
    CEFE.Raw.toSplitCL.contDiff).after Split.spatialCL.contDiff

lemma param {A : Pair → V 4 → Driver} (s : Score a A x) :
    Score a (fun i => Evolve.param (A i)) x :=
  (s.prodMk s.partials).after (contDiff_fst.prodMk (contDiff_snd.prodMk
    (contDiff_const (c := (0 : Current)))))

end Score

/-! ## The window

Where we allow a driver variation. Choose an open window containing
the inner bottom disk, within the lip and landing under the chart
in the punctured ball on which we control variations. Keep its
outer portion over the broad strip of agreement for all labels. -/

def disk (P : Pattern) : Set (V 3) := {y | rad y ≤ 3 * P.B}

lemma compact_disk {P} : IsCompact (disk P) := isCompact_rad_le _

section
def chart (P : Pattern) (b : Bool) := if b then P.plusChart else P.minusChart

variable {P : Pattern} {b : Bool}

lemma chart_seam {g} : seam P b g = Coord.pullback (chart P b) g := by cases b <;> rfl

lemma cd_chart (h : P.Good) : ContDiff ℝ ∞ (chart P b) := by
  cases b
  · exact h.cd_minusChart
  · exact h.cd_plusChart

lemma sp_chart (p) : sp (chart P b p) = sp p := by cases b <;> exact sp_tx ..

def target (P : Pattern) : Set (V 4) :=
  {p | p ≠ 0 ∧ rad p < 10 * P.B ∧ |p 0| < 2 * P.B}

lemma open_target : IsOpen (target P) :=
  isClosed_singleton.isOpen_compl.inter
    ((isOpen_lt continuous_rad continuous_const).inter
      (isOpen_lt (continuous_apply 0).abs continuous_const))

structure Window (P : Pattern) (b : Bool) (N : Set (V 4)) : Prop where
  isOpen : IsOpen N
  bottom (y) : y ∈ disk P → tx 0 y ∈ N
  maps : MapsTo (chart P b) N (target P)

lemma Window.near {N} (h : Window P b N) : N ∈ 𝓝ˢ (tx 0 '' disk P) :=
  h.isOpen.mem_nhdsSet.mpr (by rintro _ ⟨_, hx, rfl⟩; exact h.bottom _ hx)

lemma window (h : P.Good) (b) {U} (u : ∀ y ∈ disk P, U ∈ 𝓝 (tx 0 y)) :
    ∃ N ⊆ U, Window P b N := by
  refine ⟨_, inter_subset_left.trans interior_subset,
    isOpen_interior.inter (open_target.preimage (cd_chart h).continuous), ?_,
    fun _ a => a.2⟩
  intro y hy
  refine ⟨mem_interior_iff_mem_nhds.mpr (u y hy), ?_⟩
  have f : chart P b (tx 0 y) ≠ 0 ∧ chart P b (tx 0 y) ∈ P.slab := by
    cases b <;> simp [chart, P.plus_bottom, P.minus_bottom, h.plus_ne, h.minus_ne,
      Pattern.slab, h.minus_le_plus]
  refine ⟨f.1, (h.slab_rad f.2).trans_lt ?_, (h.abs_le f.2).trans_lt ?_⟩
  · rw [sp_chart, sp_tx]
    linarith [show rad y ≤ _ from hy, h.B_pos]
  · linarith [h.B_pos]

end

section

variable {X : Type} [TopologicalSpace X]

def collarG (r : Raw X) (P : Pattern) (b : Bool) (x : X) := seam P b (r.g x)

/-- Input facts used to study variations in a row. -/
structure Ground (r : Raw X) (P : Pattern) (b : Bool) (d : X → Data) (N : Set (V 4)) :
    Prop where
  good : P.Good
  ready : r.Ready (10 * P.B)
  window : Window P b N
  sliced (x p) : p ∈ N → Sliced (collarG r P b x p)
  flat (i j y) : 2.5 * P.B ≤ rad y → d (r.label i) y = d (r.label j) y

variable {r : Raw X} {P : Pattern} {b : Bool} {d : X → Data} {N : Set (V 4)}
  {ι : Type} {a : Ripple ι} {h : V 4 → Mat 4 4} {p : V 4} {y : V 3}

namespace Ground
variable (g : Ground r P b d N)
include g

lemma common (i j : Pair) (hp : p ∈ N) (hy : 2 * P.B < rad (sp p)) :
    collarG r P b (r.label i) =ᶠ[𝓝 p] collarG r P b (r.label j) := by
  filter_upwards [g.window.isOpen.mem_nhds hp,
    (continuous_rad.comp continuous_sp).continuousAt.eventually (lt_mem_nhds hy)]
    with q h e
  have m := g.window.maps h
  rw [collarG, collarG, chart_seam, chart_seam, Coord.pullback, Coord.pullback,
    g.ready.broad i j _ m.2.1 (by rw [sp_chart]; exact m.2.2.trans e)]

lemma neighborhood (hp : p ∈ N) (x) :
    ∀ᶠ q in 𝓝 p, Sliced (collarG r P b x q) :=
  eventually_of_mem (g.window.isOpen.mem_nhds hp) (g.sliced x)

lemma score (hp : p ∈ N) (s : a.Start r (10 * P.B) h) :
    Score a (collarG r P b ∘ r.label) p := by
  have base : Score a (r.g ∘ r.label) (chart P b p) :=
    ⟨h, eventually_of_mem (open_target.mem_nhds (g.window.maps hp))
      fun _ m => s.varies _ m.1 m.2.1⟩
  have d := cd_chart (b := b) g.good
  have j := Score.fixed (x := p) s.step (Eventually.of_forall
    fun _ => d.contDiffAt.jacmat (by decide))
  simp only [Function.comp_def, collarG, chart_seam]
  exact ((base.pre d).prodMk j).after (contDiff_fst.pull contDiff_snd)

lemma data (hy : 2.5 * P.B < rad y) (i j) :
    d (r.label i) =ᶠ[𝓝 y] d (r.label j) :=
  (continuous_rad.continuousAt.eventually (le_mem_nhds hy)).mono fun _ => g.flat i j _

end Ground

/-! ## Exploring a returned wing -/

/-- Certification through the compacta of a row. -/
structure Ticket (r : Raw X) (P : Pattern) (m R : ℝ) (b : Bool)
    (d : X → Data) (N : Set (V 4)) (s : X → CapWing) (t : Script X) (n : ℕ)
    : Prop where
  ground : Ground r P b d N
  past (x) : Past ∞ m R (d x) (s x).c (s x).K (s x).v
  matches_in (y : V 3) : y ∈ disk P → ∀ᶠ p in 𝓝 (tx 0 y), ∀ x,
    (s x).c.g p = collarG r P b x p ∧ (s x).c.Ω p = 1
  keeps : t.Keeps (fun _ => n) N d (collarG r P b) (fun x => (s x).c)
  hit (x) : t.LipTrace (disk P) (collarG r P b) x
  metric (x : X) (p : V 4) : p ∈ (s x).K →
    ∀ᶠ q in 𝓝 p, TendsCAt ∞ (𝓝 x) (fun i => (s i).c.g) (s x).c.g q
  works (x : X) (p : V 4) : p ∈ (s x).K → ∀ᶠ q in 𝓝 p, ∀ x', t.Works (fun i => (s i).c) x' q

namespace Ticket

open CEFE PDE
variable {m R : ℝ} {s : X → CapWing} {t : Script X} {n : ℕ}
  (k : Ticket r P m R b d N s t n)
include k

lemma width : 0 < P.B := k.ground.good.B_pos

lemma flat (i j) (hy : 2.5 * P.B < rad y) :
    t.D (r.label i) y = t.D (r.label j) y :=
  k.keeps.locality _ _ _ (k.ground.data hy i j)

lemma off (hp : p ∉ N) :
    ∀ᶠ q in 𝓝 p, ∀ x z, t.A x q = t.A z q := by
  filter_upwards [k.keeps.driver.support p hp] with q h x z
  rw [← sub_eq_zero, k.keeps.driver.law x z rfl, h, zero_smul]

lemma outside_driver [CEFE.BridgeAPI] (hy : 2 * P.B < rad (sp p)) (i j) :
    t.A (r.label i) p = t.A (r.label j) p := by
  by_cases h : p ∈ N
  · rw [← sub_eq_zero, k.keeps.driver.law _ _ rfl, lipGauge, lipGauge,
      read_germ (k.ground.common i j h hy), sub_self, smul_zero]
  · exact (k.off h).self_of_nhds _ _

/-- Exterior bottom: for any pair of labels, a spacetime germ of agreement. -/
lemma exterior [CEFE.BridgeAPI] [FinitePropagation] (i j : Pair)
    (hy : 2.5 * P.B ≤ rad y) (hR : rad y ≤ 10 * R) :
    ∀ᶠ p in 𝓝 (tx 0 y),
      (s (r.label i)).c.g p = (s (r.label j)).c.g p ∧
      (s (r.label i)).c.Ω p = (s (r.label j)).c.Ω p := by
  have h : 2 * P.B < rad (sp (tx 0 y)) := by rw [sp_tx]; linarith [k.width]
  rcases hy.eq_or_lt with e | e
  · have hd : y ∈ disk P := show rad y ≤ 3 * P.B by linarith [k.width]
    filter_upwards [k.matches_in y hd, k.ground.common i j (k.ground.window.bottom y hd) h]
      with p m g
    exact ⟨(m _).1.trans (g.trans (m _).1.symm), (m _).2.trans (m _).2.symm⟩
  · have b := (k.past (r.label i)).bottom.mpr hR
    have w := k.works _ _ b
    refine k.keeps.agree (k.metric _ _ b).self_of_nhds.contDiffAt.continuousAt
      (w.mono fun _ a => a _) (w.mono fun _ a => a _) ?_ (k.ground.data e i j)
    exact ((continuous_rad.comp continuous_sp).continuousAt.eventually
      (lt_mem_nhds h)).mono fun _ h => k.outside_driver h i j

variable (a0 : a.Start r (10 * P.B) h)
include a0

/-- The Cauchy-source slope everywhere. On the disk, use exact lift;
on the exterior, label independence. -/
lemma source [a.l.NeBot] (y : V 3) :
    TendsCAt ∞ a.l
      (fun i => (a.t i)⁻¹ • (t.D (r.label (a.q i)) - t.D (r.label (a.p i))))
      (Score.jump a (t.D ∘ r.label)) y := by
  rcases lt_or_ge (2.5 * P.B) (rad y) with l | l
  · exact Score.level (f := t.D ∘ r.label)
      ((continuous_rad.continuousAt.eventually (lt_mem_nhds l)).mono
        (fun _ m i j => k.flat i j m))
  have v : rad y < 3 * P.B := by linarith [k.width]
  have b := k.ground.window.bottom y v.le
  have c : Score a (t.D ∘ r.label) y :=
    ((k.ground.score b a0).data (k.ground.neighborhood b _)).congr
      ((continuous_rad.continuousAt.eventually (ge_mem_nhds v)).mono
        (fun _ l i => (k.hit (r.label i) _ l).symm))
  exact c.varies.self_of_nhds.slope

variable [EvolutionAPI]

/-- On the window, the driver minus driver at root is the cutoff
times the difference of the seam-induced drivers; off the window,
nothing to prove. -/
lemma driver (hp : p ∈ (s (r.label a.root)).K) :
    Score a (t.A ∘ r.label) p := by
  have r₀ : Score a (fun _ => t.A (r.label a.root)) p :=
    Score.fixed a0.step ((k.works _ _ hp).mono fun _ w => (w _).driver.contDiffAt)
  by_cases e : p ∈ N
  · have c := (k.ground.score e a0).gauge (k.ground.neighborhood e _)
    have χ : Score a (fun _ => t.χ) p := Score.fixed a0.step
      (Eventually.of_forall fun _ => k.keeps.driver.smooth.contDiffAt)
    have d : ContDiff ℝ ∞ (fun z : ℝ × Driver × Driver × Driver =>
        z.1 • (z.2.1 - z.2.2.1) + z.2.2.2) :=
      (contDiff_fst.smul (contDiff_snd.fst.sub contDiff_snd.snd.fst)).add contDiff_snd.snd.snd
    exact ((χ.prodMk (c.prodMk (c.center.prodMk r₀))).after d).congr
      (Eventually.of_forall fun _ i =>
        (sub_eq_iff_eq_add.mp (k.keeps.driver.law (r.label i) _ rfl _)).symm)
  · exact r₀.congr ((k.off e).mono fun _ d _ => d _ _)

variable [VarSymAPI] [FinitePropagation] [a.l.NeBot]

/-- Return to the PDE stability argument with the new (smooth)
root as reference. Paired evolutions converge to it, and we can
again take fixed lenses through each root point. -/
lemma state (p) (hp : p ∈ (s (r.label a.root)).K) :
    Score a (t.u ∘ r.label) p := by
  let x := r.label a.root
  let K := (s x).K
  let A := Evolve.param ∘ t.A
  let g i := (s i).c.g
  have stream {w : ι → X} (tw : Tendsto w a.l (𝓝 x))
      (hA : ∀ z ∈ K, ∀ᶠ y in 𝓝 z, TendsCAt ∞ a.l (A ∘ w) (A x) y) :
      Stream t.S a.l K (A x) (t.u x) (A ∘ w) (t.D ∘ w) (t.u ∘ w) (g ∘ w) :=
    ⟨hA,
      fun _ h => (k.works x _ h).mono fun _ k => (k x).state.reindex tw,
      fun _ h => (tendsto_snd.eventually (k.works x _ h)).mono fun _ k => (k _).valid⟩
  have hA z (hz : z ∈ K) := (k.driver a0 hz).param.varies
  have t₀ := k.ground.ready.continuous.tendsto a.root
  have l := stream (t₀.comp a0.left) (fun _ h => (hA _ h).mono fun _ a => a.base)
  have r₀ := stream (t₀.comp a0.right) (fun _ h => (hA _ h).mono fun _ a => a.right)
  have c := k.past x
  have lens : Lenses a.l (g ∘ r.label ∘ a.q) K :=
    lenses (by decide : 1 ≤ ∞) (Quiet.Buffer.safe_past (c.of_le (by decide)))
      (fun _ h => (c.vacuum h).self_of_nhds.sliced.self_of_nhds)
      (fun _ h => (k.metric x _ h).mono fun _ a => a.reindex (t₀.comp a0.right))
  obtain ⟨d, e⟩ := secant (s := fun i => (a.t i)⁻¹) c.compact l r₀
    (fun _ h => ((k.works x _ h).self_of_nhds x).valid.dom)
    (fun _ h => (hA _ h).mono fun _ a => a.slope)
    (fun _ _ => Eventually.of_forall (k.source a0)) lens
  exact ⟨d, ((l.conv p hp).and (e p hp)).mono fun _ z => ⟨a0.step, z.1, z.2⟩⟩

lemma shake : ∃ v, ∀ z ∈ (s (r.label a.root)).K, ∀ᶠ y in 𝓝 z, a.Shake (s ∘ r.label) v y := by
  let f i p := ((s (r.label i)).c.g p, (s (r.label i)).c.Ω p)
  have e z (h : z ∈ (s (r.label a.root)).K) : Score a f z :=
    (((k.state a0 z h).prodMk (k.driver a0 h)).after Script.cd_display).congr
      (Eventually.of_forall fun _ _ => k.keeps.read _ _)
  exact ⟨⟨_, _, 0⟩, fun z h => (e z h).varies.mono fun _ v => ⟨v.fst, v.snd⟩⟩

end Ticket
end

/-! ## Geometry in a fixed row -/

section
variable {X : Type} [TopologicalSpace X]

lemma compact_cut [T2Space X] {K : Set X} (h : IsCompact K)
    {Y : Type} [TopologicalSpace Y] {s : Set Y} {f : X → Y}
    (d : ∀ x ∈ K, ContinuousAt f x) (c : IsClosed s) :
    IsCompact {x ∈ K | f x ∈ s} :=
  h.of_isClosed_subset
    (ContinuousOn.preimage_isClosed_of_isClosed
      (fun x hx => (d x hx).continuousWithinAt) h.isClosed c)
    inter_subset_left

lemma continuous_graph [T2Space X] {Y : Type} [TopologicalSpace Y]
    {f : X → Y} (h : IsCompact {z : X × Y | z.2 = f z.1}) : Continuous f := by
  refine continuous_iff_isClosed.mpr fun s hs => ?_
  have e : f ⁻¹' s = Prod.fst '' ({z : X × Y | z.2 = f z.1} ∩ Prod.snd ⁻¹' s) := by
    ext x
    constructor
    · intro hx; exact ⟨(x, f x), ⟨rfl, hx⟩, rfl⟩
    · rintro ⟨_, ⟨e, h⟩, rfl⟩
      rw [mem_preimage, ← e]
      exact h
  rw [e]
  exact ((h.inter_right (hs.preimage continuous_snd)).image continuous_fst).isClosed

open Quiet.PoleProof

lemma vertex_iff {c K v} (s : PastShape c K v) {p} (h : p ∈ K) :
    p = v ↔ c.Ω p = 0 ∧ speed c p = 0 := by
  constructor
  · rintro rfl; refine ⟨s.Ω_zero, ?_⟩
    simp [speed, Coord.gradUp, pd, s.crit, ← Pi.zero_def]
  · exact fun a => by_contra fun e => (s.scri h e a.1).1.ne' a.2

/-- Total smooth convergence and vacuum at a point. -/
structure Bearing (a : X → Cap) (x : X) (p : V 4) : Prop where
  g : TendsCAt ∞ (𝓝 x) (fun y => (a y).g) (a x).g p
  Ω : TendsCAt ∞ (𝓝 x) (fun y => (a y).Ω) (a x).Ω p
  d : TendsCAt ∞ (𝓝 x) (fun y => (a y).d) (a x).d p
  vac : (a x).Vacuum ∞ p

lemma Bearing.scale {a : X → Cap} {z : X × V 4} (h : Bearing a z.1 z.2) :
    ContinuousAt (fun z => (a z.1).Ω z.2) z := by
  rw [ContinuousAt, nhds_prod_eq]
  exact h.Ω.tendsto

lemma Bearing.velocity {a : X → Cap} {z : X × V 4} (h : Bearing a z.1 z.2) :
    ContinuousAt (fun z => speed (a z.1) z.2) z := by
  rw [ContinuousAt, nhds_prod_eq]
  unfold speed Coord.gradUp
  refine (tendsto_pi_nhds.mp ((h.g.tendsto.matrix_inv
    h.vac.sliced.self_of_nhds.det_ne).matrix_mulVec ?_)) 0
  exact tendsto_pi_nhds.mpr fun i =>
    (ContinuousLinearMap.apply ℝ ℝ (Pi.single i 1)).continuous.continuousAt.tendsto.comp
      (h.Ω.fderiv_right (m := 0) (by decide)).tendsto

lemma Bearing.test {a : X → Cap} {z : X × V 4} (h : Bearing a z.1 z.2) {v r} :
    ContinuousAt (fun z => mask v r (a z.1) z.2) z :=
  ((continuousAt_snd.dist continuousAt_const).sub continuousAt_const).max h.velocity

/-- A common buffer and carving mask, throughout a single row. -/
structure Cradle (s : X → CapWing) (M : Set (V 4)) (v : V 4) (r : ℝ) : Prop where
  compact : IsCompact M
  bearing (x p) : p ∈ M → Bearing (fun y => (s y).c) x p
  iff (x p) : p ∈ (s x).K ↔ p ∈ M ∧ Region (s x).c (mask v r (s x).c) p
  deep (x) : (s x).K ⊆ interior M
  strict (x p) : p ∈ (s x).K → p ≠ (s x).v → 0 < mask v r (s x).c p
  shape (x) : PastShape (s x).c (s x).K (s x).v

namespace Cradle
variable {s : X → CapWing} {M v r} (c : Cradle s M v r) {x : X} {p : V 4}
include c

lemma through (hp : p ∈ (s x).K) :
    ∀ᶠ z in 𝓝 (x, p), Bearing (fun y => (s y).c) z.1 z.2 :=
  (continuous_snd.continuousAt.eventually (mem_interior_iff_mem_nhds.mp (c.deep x hp))).mono
    fun _ => c.bearing _ _

lemma mem (hp : p ∈ (s x).K) (a : 0 < (s x).c.Ω p) :
    ∀ᶠ z in 𝓝 x ×ˢ 𝓝 p, 0 ≤ z.2 0 → z.2 ∈ (s z.1).K := by
  rw [← nhds_prod_eq]
  have b := (c.through hp).self_of_nhds
  have t := c.strict x p hp (by rintro rfl; exact a.ne' (c.shape x).Ω_zero)
  filter_upwards [
    continuous_snd.continuousAt.eventually (mem_interior_iff_mem_nhds.mp (c.deep x hp)),
    (Bearing.scale (z := (x, p)) b).eventually (le_mem_nhds a),
    (Bearing.test (z := (x, p)) b).eventually (le_mem_nhds t)]
    with _ m a t h using (c.iff _ _).mpr ⟨m, h, a, t⟩

lemma equal_of_cap {x y} (e : (s x).c = (s y).c) : s x = s y := by
  have h : (s x).K = (s y).K := by ext; rw [c.iff, c.iff, e]
  have j : (s x).v = (s y).v := by
    rw [vertex_iff (c.shape y) (h ▸ (c.shape x).vertex), ← e,
      ← vertex_iff (c.shape x) (c.shape x).vertex]
  exact (congr (congrArg₂ CapWing.mk e h) j :)

variable [CompactSpace X] [T2Space X]

lemma total : IsCompact {z : X × V 4 | z.2 ∈ (s z.1).K} := by
  have d := compact_cut (X := X × V 4) (isCompact_univ.prod c.compact)
    (f := fun z => (z.2 0, (s z.1).c.Ω z.2, mask v r (s z.1).c z.2))
    (fun z h => ((continuous_apply 0).comp continuous_snd).continuousAt.prodMk
      ((Bearing.scale (z := z) (c.bearing _ _ h.2)).prodMk
        (Bearing.test (z := z) (c.bearing _ _ h.2))))
    ((isClosed_Ici (a := 0)).prod ((isClosed_Ici (a := 0)).prod (isClosed_Ici (a := 0))))
  simpa only [mem_prod, mem_Ici, mem_univ, true_and, c.iff, Region] using d

lemma vertex : Continuous fun x => (s x).v := by
  apply continuous_graph
  convert compact_cut c.total
    (f := fun z => ((s z.1).c.Ω z.2, speed (s z.1).c z.2))
    (fun z h =>
      have t : Bearing _ z.1 z.2 := (c.through h).self_of_nhds
      t.scale.prodMk t.velocity)
    (s := {(0, 0)}) isClosed_singleton using 1
  ext ⟨x, p⟩
  simp only [mem_ofPred, mem_singleton_iff, Prod.mk.injEq]
  constructor
  · rintro rfl
    have h := (c.shape x).vertex
    exact ⟨h, (vertex_iff (c.shape x) h).mp rfl⟩
  · exact fun h => (vertex_iff (c.shape x) h.1).mpr h.2

end Cradle
end

/-- A wing ready for the box set. -/
structure Play {X : Type} [TopologicalSpace X] (r : Raw X) (P : Pattern) (m R : ℝ)
    (b : Bool) (d : X → Data) (s : X → CapWing) : Prop where
  wing : BoxSet.Wing r P m R b d s
  shake {ι} (a : Ripple ι) [a.l.NeBot] {h} : a.Start r (10 * P.B) h →
    ∃ v, ∀ z ∈ (s (r.label a.root)).K, ∀ᶠ y in 𝓝 z, a.Shake (s ∘ r.label) v y

/-! ## Indexing by rows -/

open Bridge

variable {X : ℕ → Type}

lemma tail_iff {P : Sigma X → Prop} :
    (∀ᶠ i in tail X, P i) ↔ ∀ᶠ n in atTop, ∀ x : X n, P ⟨n, x⟩ := by
  constructor
  · rintro ⟨s, h, g⟩
    exact Eventually.mono (show ∀ᶠ n in atTop, n ∈ s from h) fun _ hn _ => g hn
  · intro h; exact ⟨_, h, fun i hi => hi i.2⟩

lemma tail_tendsto : Tendsto Sigma.fst (tail X) atTop := tendsto_comap

/-- The required equality pairs. -/
inductive Paired (r : ∀ n, Raw (X n)) (b : Bool) : Sigma X → Sigma X → Prop
  | mk (n) (i j : Pair) (h : i b = j b) : Paired r b ⟨n, (r n).label i⟩ ⟨n, (r n).label j⟩

lemma collar {C : Set (V 3)} (c : IsCompact C) {Q : Sigma X × V 4 → Prop}
    (h : ∀ y ∈ C, ∀ᶠ z in tail X ×ˢ 𝓝 (tx 0 y), Q z) :
    ∀ᶠ n in atTop, ∀ y ∈ C, ∀ᶠ p in 𝓝 (tx 0 y), ∀ x : X n, Q (⟨n, x⟩, p) := by
  have t : ∀ᶠ z in tail X ×ˢ 𝓝ˢ (tx 0 '' C), Q z := by
    apply (c.image (continuous_const.tx continuous_id)).mem_prod_nhdsSet_of_forall
    rintro _ ⟨_, hx, rfl⟩; exact h _ hx
  obtain ⟨A, a, B, b, e⟩ := eventually_prod_iff.mp t
  refine (tail_iff.mp a).mono fun n hn y hy => ?_
  have b' : ∀ᶠ p in 𝓝 (tx 0 y), B p := nhds_le_nhdsSet (show tx 0 y ∈ tx 0 '' C from ⟨_, hy, rfl⟩) b
  exact b'.mono fun _ hb x => e (hn x) hb

variable [∀ n, TopologicalSpace (X n)] {r : ∀ n, Raw (X n)}
  {P : Pattern} {b : Bool}

lemma index : Index (tail X) Sigma.fst (Paired r b) :=
  ⟨rfl, continuous_sigma (fun _ => continuous_const), by rintro _ _ ⟨⟩; rfl⟩

lemma polish {Y Z : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] {k : ℕ} {j} (le : k ≤ j)
    {f : Sigma X → Y → Z} {g : Y → Z} {U : Set Y} {p}
    (hp : U ∈ 𝓝 p) (h : TendsCOn j (tail X) f g U)
    (t : ∀ᶠ n in atTop, ∀ x : X n,
      TendsCOn ∞ (𝓝 x) (fun y => f ⟨n, y⟩) (f ⟨n, x⟩) U) :
    Polished k (tail X) f g p := by
  have b : Fine (tail X) f p := by
    filter_upwards [tendsto_fst.eventually (tail_tendsto.eventually t), tendsto_snd.eventually hp]
      with z a u
    rw [Sigma.nhds_eq]
    exact tends_map (a z.1.2 _ u)
  exact ⟨⟨eventually_of_mem hp fun _ m => (h _ m).of_le (by exact_mod_cast le),
    fun _ => b.mono fun _ a => a.contDiffAt⟩, b⟩

lemma Bearing.row {a : Sigma X → Cap} {n} {x : X n} {p}
    (h : Bearing a ⟨n, x⟩ p) : Bearing (fun y => a ⟨n, y⟩) x p :=
  have t := continuous_sigmaMk.tendsto x
  ⟨h.g.reindex t, h.Ω.reindex t, h.d.reindex t, h.vac⟩

def chamberMetric (r : ∀ n, Raw (X n)) (P : Pattern) (b : Bool) (i : Sigma X) :=
  seam P b ((r i.1).g i.2)

/-! ## Assembling row-wise wings -/

def shells (a : Sigma X → Cap) (L : Sigma X → Set (V 4)) (w : Sigma X → V 4)
    (n) (x : X n) : CapWing := ⟨a ⟨n, x⟩, L ⟨n, x⟩, w ⟨n, x⟩⟩

namespace Reply

open Quiet.PoleProof

variable {m R : ℝ} {K : Set (V 4)} {v : V 4} {f : Sigma X → Data}
  {a : Sigma X → Cap} {L : Sigma X → Set (V 4)} {w : Sigma X → V 4}
  (h : Reply (tail X) (Paired r b) m R K v (Deck.disk P) f (chamberMetric r P b) a L w)
include h

lemma bearing (p) (hp : p ∈ K) :
    ∀ᶠ z in tail X ×ˢ 𝓝 p, Bearing a z.1 z.2 := by
  filter_upwards [h.metric p hp, h.scale p hp, h.divided p hp, h.vacuum p hp]
    with _ g o d v using ⟨g, o, d, v⟩

variable {t : Script (Sigma X)} {N : Set (V 4)}
  (record : t.Record (tail X) K (Deck.disk P) Sigma.fst N f (chamberMetric r P b) a)
include record

/-- Read a common buffer for late rows. We have convergence of
fields, vacuum, and the carving criterion through the old compactum.
New compacta need not be subsets of the old, but they stay strictly
inside this buffer. -/
lemma cradle (c : IsCompact K) :
    ∀ᶠ n in atTop, ∃ M r, Cradle (shells a L w n) M v r ∧
      ∀ p ∈ M, ∀ x : X n, t.Works a ⟨n, x⟩ p := by
  obtain ⟨ρ, carve, strict⟩ := h.carve
  obtain ⟨M, m, k, through⟩ := buffer
    c (fun p hp => (h.bearing p hp).and ((carve.iff hp).and (record.works p hp)))
  have deep : ∀ᶠ i in tail X, ∀ p ∈ L i, p ∈ interior M :=
    carve.tight fun _ hp => tendsto_snd.eventually
      (isOpen_interior.mem_nhds (subset_interior_iff_mem_nhdsSet.mpr m hp))
  filter_upwards [tail_iff.mp through, tail_iff.mp deep, tail_iff.mp strict, tail_iff.mp h.past]
    with n t d s l
  refine ⟨M, ρ, ⟨k, fun x p hp => (t x p hp).self_of_nhds.1.row, ?_, fun x _ => d x _, s,
    fun x => (l x).toPastShape⟩, fun p hp x => (t x p hp).self_of_nhds.2.2⟩
  intro x p
  have e : p ∈ L ⟨n, x⟩ → p ∈ M := fun hp => interior_subset (d x p hp)
  exact ⟨fun hp => ⟨e hp, (t x p (e hp)).self_of_nhds.2.1.mp hp⟩,
    fun hp => (t x p hp.1).self_of_nhds.2.1.mpr hp.2⟩

variable [CEFE.BridgeAPI] [PDE.FinitePropagation] [CEFE.EvolutionAPI] [PDE.VarSymAPI]

lemma wing [∀ n, CompactSpace (X n)] [∀ n, T2Space (X n)]
    (c : IsCompact K) (g : ∀ᶠ n in atTop, Ground (r n) P b (fun x => f ⟨n, x⟩) N) :
    ∀ᶠ n in atTop, Play (r n) P m R b (fun x => f ⟨n, x⟩) (shells a L w n) := by
  filter_upwards [h.cradle record c, tail_iff.mp h.past, tail_iff.mp h.pair,
    collar compact_disk h.disk, collar (compact_shelf R) h.shelf, g,
    tail_iff.mp record.hit, tail_iff.mp h.star]
    with n ⟨_, _, d, e⟩ past pair inner outer g hit star
  have tick : Ticket (r n) P m R b (fun x => f ⟨n, x⟩) N (shells a L w n)
      (t.pre (Sigma.mk n)) n := by
    refine ⟨g, past, inner, record.keeps.pre (Sigma.mk n), hit, ?_, ?_⟩
    · exact fun x p hp =>
        eventually_of_mem (mem_interior_iff_mem_nhds.mp (d.deep x hp))
          (fun q hq => (d.bearing x q hq).g)
    · exact fun x p hp =>
        eventually_of_mem (mem_interior_iff_mem_nhds.mp (d.deep x hp))
          (fun q hq z => (e q hq z).pre continuous_sigmaMk.continuousAt)
  refine ⟨?_, fun _ _ _ a => tick.shake a⟩
  exact {
    star := star
    exterior := fun i j _ => tick.exterior i j
    past := past
    pair := fun _ _ e => d.equal_of_cap (pair _ _ (.mk _ _ _ e))
    compact := d.total
    vertex := d.vertex
    local_mem := fun _ _ => d.mem
    metric := fun _ _ hp => (d.through hp).mono fun _ => Bearing.g
    scale := fun _ _ hp => (d.through hp).mono fun _ => Bearing.Ω
    match_in := inner
    align := fun y r t => outer y ⟨r, t⟩
    divided := fun _ _ hp => (d.through hp).mono fun _ => Bearing.d
    vacuum := fun _ _ hp => (d.through hp).mono fun _ => Bearing.vac
  }

end Reply

/-! ## Arguments from the bridge -/

variable {g : V 4 → Mat 4 4} {d : Legs} {U : Bool → Set (V 4)} {f : Bool → Sigma X → Data}

structure Basis (g : V 4 → Mat 4 4) (P : Pattern) (d : Legs) (r : ∀ n, Raw (X n))
    (U : Bool → Set (V 4)) (f : Bool → Sigma X → Data) : Prop where
  leg : TwinLeg order g P d
  ready (n) : (r n).Ready (10 * P.B)
  sol : Done g P d r U f

namespace Basis

variable (h : Basis g P d r U f) {y : V 3}
include h

lemma width : 0 < P.B := h.leg.good.B_pos

lemma room : 4 * (3 * P.B) < d.R := h.leg.room

lemma radius : 0 < d.R := by linarith [h.width, h.room]

lemma shelf : (wing d b).StaticEnd d.m (0.75 * d.R) := by
  intro y hy
  have e := h.leg.static y (by linarith [h.radius])
  cases b
  · exact e
  · change d.plus y = _
    rw [h.leg.join y (by unfold Pattern.D; linarith [h.room, h.width])]
    unfold Data.flipK Data.h Data.k
    rw [e]
    simp [Data.schwarzschild]

lemma inside (hy : y ∈ disk P) : U b ∈ 𝓝 (tx 0 y) :=
  (h.sol.isOpen b).mem_nhds (h.sol.bottom b y
    (le_trans (show rad y ≤ _ from hy) (by linarith [h.width])))

lemma chamber {k c K v} (p : Past k d.m d.R (wing d b) c K v) (hk : k ≤ (100 : ℕ)) :
    Chamber k d.R (wing d b) K (disk P) (seam P b g) := by
  have m := h.sol.old b
  refine ⟨compact_disk, ?_, ?_, ?_⟩
  · intro y (hy : rad y ≤ 3 * P.B)
    have t : rad y < d.R := by linarith [h.room, h.width]
    exact ⟨p.bottom.mpr (by linarith [h.radius]), t⟩
  · intro y hy
    exact eventually_of_mem (h.inside hy) fun _ a =>
      ⟨(m.smooth _ a).of_le hk, m.sliced _ a, m.ricci _ a⟩
  · intro y (hy : rad y ≤ 3 * P.B)
    exact (h.leg.seam b y (by unfold Pattern.D; linarith [h.width])).symm

lemma static (hy : rad y = d.R) :
    ∀ᶠ z in tail X ×ˢ 𝓝 y, f b z.1 z.2 = wing d b z.2 := by
  have open_y := continuous_rad.continuousAt.eventually (le_mem_nhds
    (show 0.75 * d.R < rad y by linarith [h.radius]))
  filter_upwards [tendsto_fst.eventually (tail_tendsto.eventually h.sol.adm),
    tendsto_snd.eventually open_y] with z a hz
  exact (a.static b z.1.2 z.2 hz).trans (h.shelf z.2 hz).symm

lemma pair :
    ∀ᶠ i in tail X, ∀ j, Paired r b i j → f b i = f b j :=
  (tail_tendsto.eventually h.sol.adm).mono (by rintro i a j ⟨_, _, _, e⟩; exact a.pair b _ _ e)

lemma agree (hy : y ∈ disk P) :
    ∀ᶠ z in tail X ×ˢ 𝓝 y,
      Coord.sliceData (chamberMetric r P b z.1) 0 z.2 = f b z.1 z.2 := by
  change rad y ≤ 3 * P.B at hy
  have open_y := continuous_rad.continuousAt.eventually (ge_mem_nhds
    (show rad y < 4 * P.B by linarith [h.width]))
  filter_upwards [tendsto_fst.eventually (tail_tendsto.eventually h.sol.adm),
    tendsto_snd.eventually open_y] with z a hz
  exact (a.seam b z.1.2 z.2 hz).symm

lemma field (hy : y ∈ disk P) :
    ∀ᶠ z in tail X ×ˢ 𝓝 (tx 0 y),
      Sliced (chamberMetric r P b z.1 z.2) ∧
      Coord.ricci (chamberMetric r P b z.1) z.2 = 0 ∧
      ∀ j, Paired r b z.1 j → chamberMetric r P b z.1 z.2 = chamberMetric r P b j z.2 := by
  filter_upwards [tendsto_fst.eventually (tail_tendsto.eventually h.sol.lip),
    tendsto_snd.eventually (h.inside (b := b) hy)] with z l hz
  have t := (l b).metric z.1.2
  refine ⟨t.sliced z.2 hz, t.ricci z.2 hz, ?_⟩
  obtain ⟨i, p⟩ := z
  rintro _ ⟨_, _, _, e⟩
  exact (l b).pair _ _ e hz

end Basis

variable [Cartan.RecolorAPI] [EdgeAPI] [SecondAPI] [CurvatureAPI]

/-- Prepare all input to the PDE problem on one wing, along a
sequence of rows as provided by the bridge. -/
lemma Basis.request (h : Basis g P d r U f) (b) :
    ∃ c K v, Request (tail X) Sigma.fst (Paired r b) d.m d.R (wing d b)
      c K v (disk P) (f b) (seam P b g) (chamberMetric r P b) := by
  obtain ⟨_, _, _, p, s⟩ := h.leg.past b
  have p := p.of_le (show ((70 : ℕ) : ℕ∞ω) + 10 ≤ order by decide)
  obtain ⟨_, _, p', s', n, e⟩ :=
    p.prepare_star (by decide) (by decide) s (h.chamber p (by decide))
  refine ⟨_, _, _, index, p', s', n, h.chamber p' (by decide), e, ?_, h.pair,
    fun _ => h.static, ?_, ?_, fun _ => h.field, fun _ => h.agree⟩
  · exact fun _ => polish le_rfl univ_mem (h.sol.tends b)
      (h.sol.adm.mono fun _ a _ _ _ => a.tends b _ _)
  · exact (tail_tendsto.eventually h.sol.adm).mono fun i a => a.vac b i.2
  · exact fun _ hy => polish (by decide) (h.inside hy) (h.sol.conv b)
      (h.sol.lip.mono fun _ l x => (l b).tends x)

variable [CEFE.BridgeAPI] [CEFE.InitialAPI] [WeylAPI] [CEFE.EvolutionAPI] [CEFE.DivAPI]
  [PDE.VarSymAPI] [PDE.FinitePropagation] [AxisStarAPI]

lemma Basis.build [∀ n, CompactSpace (X n)] [∀ n, MetrizableSpace (X n)]
    (h : Basis g P d r U f) :
    ∀ᶠ n in atTop, ∃ u : BoxSet (X n), u.Ready (r n) (10 * P.B) := by
  have w : ∀ᶠ n in atTop, ∀ b, ∃ s,
      Play (r n) P d.m d.R b (fun x => f b ⟨n, x⟩) s := by
    refine eventually_all.mpr fun b => ?_
    obtain ⟨_, _, _, q⟩ := h.request b
    obtain ⟨N, sub, w⟩ := window h.leg.good b (fun _ => h.inside)
    have g : ∀ᶠ n in atTop, Ground (r n) P b (fun x => f b ⟨n, x⟩) N := by
      filter_upwards [h.sol.adm, h.sol.lip] with n d l
      exact ⟨h.leg.good, h.ready n, w,
        fun x _ hp => ((l b).metric x).sliced _ (sub hp), d.exterior b⟩
    obtain ⟨_, _, _, _, a, record⟩ := q.solve w.near
    exact (a.wing record q.past.compact g).mono fun _ e => ⟨_, e⟩
  filter_upwards [h.sol.adm, w] with n d w
  choose s hs using w
  exact ⟨⟨_, _, _, _, s⟩, h.leg.good, le_rfl, h.leg.mass, h.leg.room, d,
    fun b => (hs b).wing, fun b _ a => (hs b).shake a⟩

public theorem provider [BridgeAPI] : DeckAPI := by
  constructor
  intro g a
  obtain ⟨P, d, l⟩ := a.leg
  refine ⟨10 * P.B, P.u / 2, 8 * P.B, ?_⟩
  by_contra! h
  have hu := l.good.pos
  have hb := l.good.large
  let ε (n : ℕ) : ℝ := 1 / (n + 1 : ℝ)
  choose Y space compact metrizable r ready near bad using fun n =>
    h (ε n) (by linarith) (by linarith) (by linarith) (by unfold ε; positivity)
  obtain ⟨_, _, sol⟩ :=
    BridgeAPI.build a l r ready ε tendsto_one_div_add_atTop_nhds_zero_nat near
  obtain ⟨n, u, e⟩ := (Basis.build ⟨l, ready, sol⟩).exists
  exact bad n u e

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.PRS] attribute [instance] SmoothBranching.PRS.G.Deck.provider

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.G.Deck
