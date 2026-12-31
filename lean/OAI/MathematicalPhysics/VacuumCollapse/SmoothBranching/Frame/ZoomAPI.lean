module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Frame.ReadingAPI

/-!
# Zoom and exact optical coordinates: API

See V.F1.4–5 and Hb2.

* `Ready`: aligned with a little spare regularity along the red ray.
* `ZoomPlot`: convergence assumptions along the red ray (parameters
  allowed). In particular this gives smooth convergence of exact
  coordinates at red points.
* Labeling is valid on a possibly much larger basin. For smooth convergence
  at a general labeled phase we also assume plotting at every sampled
  point along that ray to the past (but lower order suffices there).
* Also: quantitative zoom comparison in the far past; a refinement
  taking stronger local Hamiltonian bounds as input; and the
  instantaneous estimate on the scaled Hamiltonian.

Through `[ZoomAPI]`; see fields and lemmas at end.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Frame

set_option autoImplicit false

@[expose] public section

noncomputable section
open scoped VacuumCollapse.Extensions.Matrix

open Set Filter Bichar
open scoped ContDiff Topology Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise
open scoped FastInstances.Normed
sb_fix_matrix

variable {a : ℕ}

/-- Exponential decay rate for quantitative zoom comparison. -/
def Rates.gain (r : Rates) (a : ℕ) : ℝ := (2 / 5) * common a * r.κ

structure Ready (P : ℝ) (g : Met) (r : Rates) (s : ℝ → Slot a) : Prop extends
    Aligned P g r s where
  reg : RayReg P g (seam s) (a + 5 : ℕ)

/-- Coslope zero, comoving frequency 1, on the red ray. -/
def center (r : Rates) (s : ℝ → Slot a) (t : ℝ) : Phase :=
  rescale (Real.exp (-t * r.κ)) (s t).ray

/-! ## Label facts -/

section
variable {g : Met} {r : Rates} {s : ℝ → Slot a} {t : ℝ} {e l : Phase}

lemma Label.hasLabel (h : Label g r s t e l) : HasLabel g r s t e := ⟨_, h⟩
lemma Label.reaches (h : Label g r s t e l) : Reaches g r s t l := ⟨_, h⟩
lemma HasLabel.spec (h : HasLabel g r s t e) : Label g r s t e (label g r s t e) :=
  Classical.epsilon_spec h

lemma Reaches.spec (h : Reaches g r s t l) : Label g r s t (ofLabel g r s t l) l :=
  Classical.epsilon_spec h

lemma Label.label_eq (h : Label g r s t e l) : label g r s t e = l :=
  tendsto_nhds_unique h.hasLabel.spec.tendsto h.tendsto

end

/-- Convergence projectively to the red ray. -/
structure Approaches (g : Met) (s : ℝ → Slot a) (t : ℝ) (e : Phase) : Prop where
  lives (u : ℝ) (hu : u ≤ t) : Lives g t e u
  tends : Tendsto (fun u => pRay g t e u - normed (s u).ray) atBot (𝓝 0)

/-- Facts for `Ready` and `Label`. -/
structure LabelFacts (P : ℝ) (g : Met) (r : Rates) (s : ℝ → Slot a)
    (t : ℝ) (e l : Phase) : Prop where
  ofLabel_eq : ofLabel g r s t l = e
  shift {u : ℝ} (hu : Lives g t e u) : Label g r s u (ray g t e u) l
  echo (n : ℤ) : Label g r s (t + n • P) e (r.dilPhase (-(n • P)) l)
  rescaled {b : ℝ} (hb : 0 < b) : Label g r s t (rescale b e) (rescale b l)
  eventually_hasLabel : ∀ᶠ y in 𝓝 (t, e), HasLabel g r s y.1 y.2
  eventually_reaches : ∀ᶠ y in 𝓝 (t, l), Reaches g r s y.1 y.2
  dilate {d : Rates} (hd : d.normsOK) :
    Label g r (fun u => (s u).dilate d) t e (l.1 / d.speed, d.speed * l.2)
  cd_label : ContDiffAt ℝ 1 (fun y => label g r s y.1 y.2) (t, e)
  cd_ofLabel : ContDiffAt ℝ 1 (fun y => ofLabel g r s y.1 y.2) (t, l)
  label_taut (v : Phase) :
    taut l (fderiv ℝ (label g r s t) e v) = taut e v
  ofLabel_taut (v : Phase) :
    taut e (fderiv ℝ (ofLabel g r s t) l v) = taut l v
  deriv (v : Phase) :
    Tendsto (fun u => fderiv ℝ (fun e' => comoving r s u (ray g t e' u)) e v)
      atBot (𝓝 (fderiv ℝ (label g r s t) e v))
  ofLabel_ray : HasDerivAt (fun u => ofLabel g r s u l) (Bichar.field g (t, e)) t

/-! ## Coordinates near the red ray -/

section
variable (g : Met) (r : Rates) (s : ℝ → Slot a)

def inAligned (t : ℝ) (x : V 3) : V 3 :=
  coords g r s (tx t ((s t).X x))

/-- Momentum selected by the coordinate prescription. -/
def pen (z : V 4) : V 3 :=
  (sheet g r s (z 0) (coords g r s z)).2

/-- Identities valid near the ray. -/
structure CoordinatesAt (z : V 4) : Prop where
  writes : Label g r s (z 0) (sp z, pen g r s z) (plain (coords g r s z))
  gradient : grad (optical g r s) z = wav (g z) (pen g r s z)
  null : Optical g (optical g r s) z
  orthogonal (i : Fin 3) :
    bil (g z)⁻¹ (grad (optical g r s) z) (grad (fun y => coords g r s y i) z) = 0

/-- Branch property and coordinates. In families we also use the
following neighborhood assertions on the label-position side and the
Eulerian side, to ensure uniformity of the branch. -/
def ProjectsHere (t : ℝ) (x : V 3) : Prop :=
  Reaches g r s t (plain x) ∧ coords g r s (tx t (sheet g r s t x).1) = x

end

structure ZoomFacts (P : ℝ) (g : Met) (r : Rates) (s : ℝ → Slot a) : Prop where
  labelFacts {t : ℝ} {e l : Phase} (h : Label g r s t e l) : LabelFacts P g r s t e l
  hasLabel_iff (t : ℝ) (e : Phase) : HasLabel g r s t e ↔ Approaches g s t e
  label_center (t : ℝ) : Label g r s t (center r s t) (plain 0)
  label_pCol (t : ℝ) (i : Fin 2) :
    (fderiv ℝ (label g r s t) (normed (s t).ray) ((s t).pCol i)).1 =
      Pi.single i.succ (Real.exp (-t * r.b i))
  eventually_projects (t : ℝ) :
    ∀ᶠ y in 𝓝 (t, 0), ProjectsHere g r s y.1 y.2
  coordinatesAt (t : ℝ) : ∀ᶠ z in 𝓝 ((s t).pt t), CoordinatesAt g r s z
  cd_coords (t : ℝ) : ContDiffAt ℝ 1 (coords g r s) ((s t).pt t)
  coords_zero (t : ℝ) : coords g r s ((s t).pt t) = 0
  pen_center (t : ℝ) : pen g r s ((s t).pt t) = (center r s t).2
  echo_coords (n : ℤ) (t : ℝ) :
    ∀ᶠ z in 𝓝 ((s t).pt t),
      coords g r s (z + tx (n • P) 0) = r.dil (-(n • P)) * coords g r s z
  dilate_coords {d : Rates} (hd : d.normsOK) (t : ℝ) :
    ∀ᶠ z in 𝓝 ((s t).pt t),
      coords g r (fun u => (s u).dilate d) z = coords g r s z / d.speed
  pd_theta (t : ℝ) (i : Fin 2) :
    pd i.succ (inAligned g r s t) 0 = Pi.single i.succ (Real.exp (-t * r.b i))
  pd_v (t : ℝ) :
    pd 0 (inAligned g r s t) 0 0 = Real.exp (-t * r.κ)
  pure (hg : RayReg P g (seam s) (2 * a + 5 : ℕ)) (t : ℝ) :
    Taylor.cut a (fun θ : V 2 => inAligned g r s t (tx 0 θ) 0) = 0

/-! ## Quantitative comparison

Measure error in comoving coordinates. For a family of aligned
frames, `Tail` expresses that as times T tend to −∞, the maps
label ↔ comoving are the identity up to errors small to a given
exponential weight, in `C^k` near the phase in question.
-/

def labelError (g : Met) (r : Rates) (s : ℝ → Slot a) (t : ℝ) (b : ℝ) (l : Phase) : Phase :=
  Real.exp (-t * b) • (label g r s t (ofComoving r s t l) - l)

def backError (g : Met) (r : Rates) (s : ℝ → Slot a) (t : ℝ) (b : ℝ) (l : Phase) : Phase :=
  Real.exp (-t * b) • (comoving r s t (ofLabel g r s t l) - l)

variable {ι : Type}

/-- Conclusions at times T tending to −∞. No regular parameters besides
phase and time. -/
structure Tail (k : ℕ) (L : Filter ι)
    (gi : ι → Met) (ri : ι → Rates) (si : ι → ℝ → Slot a)
    (T bi : ι → ℝ) (l : Phase) : Prop where
  reaches : ∀ᶠ y in L ×ˢ 𝓝 ((0 : ℝ), l),
    Reaches (gi y.1) (ri y.1) (si y.1) (T y.1 + y.2.1) y.2.2
  hasLabel : ∀ᶠ y in L ×ˢ 𝓝 ((0 : ℝ), l),
    HasLabel (gi y.1) (ri y.1) (si y.1) (T y.1 + y.2.1)
      (ofComoving (ri y.1) (si y.1) (T y.1 + y.2.1) y.2.2)
  label_est :
    TendsCAt k L (fun i y => labelError (gi i) (ri i) (si i) (T i + y.1) (bi i) y.2)
      (fun _ => 0) (0, l)
  back_est :
    TendsCAt k L (fun i y => backError (gi i) (ri i) (si i) (T i + y.1) (bi i) y.2)
      (fun _ => 0) (0, l)

def movingH (g : Met) (r : Rates) (s : ℝ → Slot a) (t : ℝ) :=
  comovingHam g r t (s t) (field g r t (s t))

/-- Hypotheses for a local upgrade on a tail. The Hamiltonian has
bounded derivatives with exponential decay at a rate strictly
larger than the requested one. -/
structure TailBounds (k : ℕ) (L : Filter ι)
    (Pi : ι → ℝ) (gi : ι → Met) (ri : ι → Rates) (si : ι → ℝ → Slot a)
    (b' : ℝ) (l : Phase) : Prop where
  ready : ∀ᶠ i in L, Ready (Pi i) (gi i) (ri i) (si i)
  regular : ∀ᶠ y in L ×ˢ ((atBot : Filter ℝ) ×ˢ 𝓝 l),
    Regular (gi y.1) (tx y.2.1 (ofComoving (ri y.1) (si y.1) y.2.1 y.2.2).1)
  bound : ∃ C : ℝ, ∀ᶠ y in L ×ˢ ((atBot : Filter ℝ) ×ˢ 𝓝 l),
    let H := Function.uncurry (movingH (gi y.1) (ri y.1) (si y.1))
    ContDiffAt ℝ (k + 1 : ℕ) H y.2 ∧
      ∀ j ≤ k + 1, ‖iteratedFDeriv ℝ j H y.2‖ ≤ C * Real.exp (y.2.1 * b')

/-! ## Smooth convergence -/

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Plotting hypotheses to obtain zoom convergence at order k (positive). -/
structure ZoomPlot (k : ℕ) (L : Filter ι)
    (Pi : ι → E → ℝ) (gi : ι → E → Met) (ri : ι → E → Rates) (si : ι → E → ℝ → Slot a)
    (P : E → ℝ) (g : E → Met) (r : E → Rates) (s : E → ℝ → Slot a) (x : E) : Prop where
  ready : ∀ᶠ y in 𝓝 x, Ready (P y) (g y) (r y) (s y)
  eventually_ready : ∀ᶠ y in L ×ˢ 𝓝 x, Ready (Pi y.1 y.2) (gi y.1 y.2) (ri y.1 y.2) (si y.1 y.2)
  plot (t : ℝ) : PlotAt (k + a + 4 : ℕ) L gi g (x, (s x t).pt t)
  tends_P : TendsCAt (k + a + 4 : ℕ) L Pi P x
  tends_r : TendsCAt (k + 1 : ℕ) L ri r x
  tends_s (t : ℝ) :
    TendsCAt (k + 1 : ℕ) L (fun i y => si i y.1 y.2) (fun y => s y.1 y.2) (x, t)

/-- Convergence at a single labeled phase. -/
structure LabelPlotFacts (k : ℕ) (L : Filter ι)
    (gi : ι → E → Met) (ri : ι → E → Rates) (si : ι → E → ℝ → Slot a)
    (g : E → Met) (r : E → Rates) (s : E → ℝ → Slot a) (x : E)
    (t : ℝ) (e l : Phase) : Prop where
  hasLabel : ∀ᶠ y in 𝓝 (x, t, e), HasLabel (g y.1) (r y.1) (s y.1) y.2.1 y.2.2
  eventually_hasLabel : ∀ᶠ y in L ×ˢ 𝓝 (x, t, e),
    HasLabel (gi y.1 y.2.1) (ri y.1 y.2.1) (si y.1 y.2.1) y.2.2.1 y.2.2.2
  tends_label : TendsCAt k L (fun i y => label (gi i y.1) (ri i y.1) (si i y.1) y.2.1 y.2.2)
    (fun y => label (g y.1) (r y.1) (s y.1) y.2.1 y.2.2) (x, t, e)
  reaches : ∀ᶠ y in 𝓝 (x, t, l), Reaches (g y.1) (r y.1) (s y.1) y.2.1 y.2.2
  eventually_reaches : ∀ᶠ y in L ×ˢ 𝓝 (x, t, l),
    Reaches (gi y.1 y.2.1) (ri y.1 y.2.1) (si y.1 y.2.1) y.2.2.1 y.2.2.2
  tends_ofLabel : TendsCAt k L (fun i y => ofLabel (gi i y.1) (ri i y.1) (si i y.1) y.2.1 y.2.2)
    (fun y => ofLabel (g y.1) (r y.1) (s y.1) y.2.1 y.2.2) (x, t, l)
  tends_comoving {T : ι → ℝ} (hT : Tendsto T L atBot) :
    TendsCAt k L (fun i y => comoving (ri i x) (si i x) (T i) (ray (gi i x) y.1 y.2 (T i)))
      (fun y => label (g x) (r x) (s x) y.1 y.2) (t, e)

/-- Conclusions of `ZoomPlot`, for positive k. -/
structure ZoomPlotFacts (k : ℕ) (L : Filter ι)
    (gi : ι → E → Met) (ri : ι → E → Rates) (si : ι → E → ℝ → Slot a)
    (g : E → Met) (r : E → Rates) (s : E → ℝ → Slot a) (x : E) : Prop where
  labeled {t : ℝ} {e l : Phase} (h : Label (g x) (r x) (s x) t e l)
      (hp : ∀ u ≤ t, PlotAt (k + 1 : ℕ) L gi g (x, tx u (ray (g x) t e u).1)) :
      LabelPlotFacts k L gi ri si g r s x t e l
  tail {T : ι → ℝ} (hT : Tendsto T L atBot) {l : Phase} (hl : 0 < l.2 0) :
      Tail k L (fun i => gi i x) (fun i => ri i x) (fun i => si i x) T
        (fun i => (ri i x).gain a) l

  tends_coords (t : ℝ) : TendsCAt k L
      (fun i y => coords (gi i y.1) (ri i y.1) (si i y.1) y.2)
      (fun y => coords (g y.1) (r y.1) (s y.1) y.2) (x, (s x t).pt t)
  coordinatesAt (t : ℝ) : ∀ᶠ y in 𝓝 (x, (s x t).pt t),
      CoordinatesAt (g y.1) (r y.1) (s y.1) y.2
  eventually_coordinatesAt (t : ℝ) : ∀ᶠ y in L ×ˢ 𝓝 (x, (s x t).pt t),
      CoordinatesAt (gi y.1 y.2.1) (ri y.1 y.2.1) (si y.1 y.2.1) y.2.2
  projects (t : ℝ) : ∀ᶠ y in 𝓝 (x, t, 0),
      ProjectsHere (g y.1) (r y.1) (s y.1) y.2.1 y.2.2
  eventually_projects (t : ℝ) : ∀ᶠ y in L ×ˢ 𝓝 (x, t, 0),
      ProjectsHere (gi y.1 y.2.1) (ri y.1 y.2.1) (si y.1 y.2.1) y.2.2.1 y.2.2.2

/-! ## Instantaneous scaled estimate -/

/-- Same expression as `comovingHam`, but the time T used for
dilation may differ from the time t for metric evaluation. -/
def scaledH (g : Met) (r : Rates) (t : ℝ) (s u : Slot a) (T : ℝ) (l : Phase) : ℝ :=
  let e := r.dilPhase T l
  ham (s.metric u g t e.1) e.2 - l.2 ⬝ᵥ (r.speed * l.1)

/-- Estimate for an indexed family of such Hamiltonians. After paying
the indicated decay rate, they converge to zero through k derivatives,
even after arbitrarily many momentum derivatives. -/
structure ScaledSmall (k : ℕ) (L : Filter ι) (F : ι → E → Phase → ℝ)
    (T b : ι → E → ℝ) (x : E) (l : Phase) : Prop where
  value : TendsCAt k L (fun i y => Real.exp (-T i y.1 * b i y.1) * F i y.1 y.2)
      (fun _ => 0) (x, l)
  momentum (m : ℕ) : TendsCAt k L
      (fun i y => Real.exp (-T i y.1 * b i y.1) •
        iteratedFDeriv ℝ m (fun p => F i y.1 (y.2.1, p)) y.2.2)
      (fun _ => 0) (x, l)

class ZoomAPI : Prop where
  zoom {a : ℕ} {P : ℝ} {g : Met} {r : Rates} {s : ℝ → Slot a} :
      Ready P g r s → ZoomFacts P g r s
  plot {ι E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
      {a : ℕ} {k : ℕ} {L : Filter ι}
      {Pi : ι → E → ℝ} {gi : ι → E → Met} {ri : ι → E → Rates} {si : ι → E → ℝ → Slot a}
      {P : E → ℝ} {g : E → Met} {r : E → Rates} {s : E → ℝ → Slot a} {x : E} :
      ZoomPlot k L Pi gi ri si P g r s x → 1 ≤ k →
      ZoomPlotFacts k L gi ri si g r s x
  tail_of_bounds {ι : Type} {a k : ℕ} {L : Filter ι} (hk : 1 ≤ k)
      {Pi : ι → ℝ} {gi : ι → Met} {ri : ι → Rates} {si : ι → ℝ → Slot a}
      {l : Phase} (hl : 0 < l.2 0)
      {b b' : ℝ} (hb : 0 < b) (hb' : b < b') (h : TailBounds k L Pi gi ri si b' l)
      {T : ι → ℝ} (hT : Tendsto T L atBot) :
      Tail k L gi ri si T (fun _ => b) l
  /-- Instantaneous estimate. Parameter-dependent dilation time tends to −∞
  as a large negative scalar times a smoothly converging coefficient.
  The rate here has a little margin over `Rates.gain`. -/
  scaled_est {ι E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
      {a k : ℕ} {L : Filter ι} {x : E}
      {gi : ι → E → Met} {ri : ι → E → Rates} {si ui : ι → E → Slot a}
      {ti : ι → E → ℝ} {g : E → Met} {r : E → Rates} {s : E → Slot a} {t : E → ℝ}
      (hv : (r x).Valid a) (ho : (s x).OK)
      (hg : PlotAt (k + a + 2 : ℕ) L gi g (x, (s x).pt (t x)))
      (ht : TendsCAt k L ti t x) (hs : TendsCAt k L si s x) (hr : TendsCAt k L ri r x)
      (hu : ∀ᶠ y in L ×ˢ 𝓝 x,
        (ui y.1 y.2).X = (field (gi y.1 y.2) (ri y.1 y.2) (ti y.1 y.2) (si y.1 y.2)).X)
      {D : ι → ℝ} (hD : Tendsto D L atBot)
      {T : ι → E → ℝ} {q : E → ℝ} (hq : 0 < q x)
      (hT : TendsCAt k L (fun i y => T i y / D i) q x)
      {l : Phase} (hl : 0 < l.2 0) :
      ScaledSmall k L (fun i y => scaledH (gi i y) (ri i y) (ti i y)
        (si i y) (ui i y) (T i y)) T (fun i y => (21 / 50) * common a * (ri i y).κ) x l

export ZoomAPI (tail_of_bounds scaled_est)

lemma Ready.facts [ZoomAPI] {P : ℝ} {g : Met} {r : Rates} {s : ℝ → Slot a}
    (h : Ready P g r s) : ZoomFacts P g r s :=
  ZoomAPI.zoom h

lemma ZoomPlot.facts [ZoomAPI] [CompleteSpace E]
    {k : ℕ} {L : Filter ι}
    {Pi : ι → E → ℝ} {gi : ι → E → Met} {ri : ι → E → Rates} {si : ι → E → ℝ → Slot a}
    {P : E → ℝ} {g : E → Met} {r : E → Rates} {s : E → ℝ → Slot a} {x : E}
    (h : ZoomPlot k L Pi gi ri si P g r s x) (hk : 1 ≤ k) :
    ZoomPlotFacts k L gi ri si g r s x :=
  ZoomAPI.plot h hk

/-! ## Constructors and consequences -/

section
open SmoothBranching.Extensions

variable {k : ℕ} {P : ℝ} {g : Met} {r : Rates} {s : ℝ → Slot a}

lemma Label.facts [ZoomAPI] {t : ℝ} {e l : Phase}
    (h : Label g r s t e l) (hr : Ready P g r s) :
    LabelFacts P g r s t e l :=
  hr.facts.labelFacts h

lemma RayReg.mono {e : Phase} {k k' : ℕ∞ω} (h : RayReg P g e k) (hle : k' ≤ k) :
    RayReg P g e k' :=
  fun t ht => (h t ht).of_le hle

lemma Red.ready [ReadingAPI] {e : Phase} (h : Red a P g e r)
    (hg : RayReg P g e (a + 5 : ℕ)) {d : Rates} (hd : d.normsOK) :
    Ready P g r (readSlots a P g e d) ∧ seam (readSlots a P g e d) = e := by
  obtain ⟨ha, he, -⟩ := h.facts.slots (hg.mono (Nat.cast_le.mpr (by omega))) hd
  exact ⟨⟨ha, he.symm ▸ hg⟩, he⟩

lemma Aligned.zoomPlot_const [ReadingAPI] {L : Filter ι} {x : E}
    (h : Aligned P g r s) (hk : 1 ≤ k)
    (hg : RayReg P g (seam s) (k + a + 4 : ℕ)) :
    ZoomPlot k L (fun _ _ => P) (fun _ _ => g) (fun _ _ => r) (fun _ _ => s)
      (fun _ => P) (fun _ => g) (fun _ => r) (fun _ => s) x := by
  have ready : Ready P g r s := ⟨h, hg.mono (Nat.cast_le.mpr (by omega))⟩
  have hs : ContDiff ℝ (k + 1 : ℕ) s :=
    h.facts.cd_of_reg (hg.mono (Nat.cast_le.mpr (by omega)))
  refine ⟨.of_forall (fun _ => ready), .of_forall (fun _ => ready),
    ?_, tendsCAt_const tendsto_const_nhds, tendsCAt_const tendsto_const_nhds, ?_⟩
  · intro t
    apply plotAt_dummy _ (h.good t).reg (tendsto_snd.eventually (h.good t).reg.eventually)
    rw [h.facts.pt]
    exact (h.facts.red.facts.reg hg t).tendsCAt
  · intro t
    exact (hs.comp contDiff_snd).contDiffAt.tendsCAt

lemma Aligned.cd_coords [ReadingAPI] [ZoomAPI]
    (h : Aligned P g r s) (hk : 1 ≤ k)
    (hg : RayReg P g (seam s) (k + a + 4 : ℕ)) (t : ℝ) :
    ContDiffAt ℝ k (coords g r s) ((s t).pt t) := by
  have hp := h.zoomPlot_const (L := (⊤ : Filter ℝ)) (x := (0 : ℝ)) hk hg
  exact ((hp.facts hk).tends_coords t).contDiffAt.comp (f := fun z => ((0 : ℝ), z)) _
    (contDiffAt_const.prodMk contDiffAt_id)

end

/-- Canonical zoom readings under `Follow`, e.g. with a safe seed. -/
lemma Follow.zoomPlot [ReadingAPI] [CompleteSpace E]
    {k m : ℕ} {L : Filter ι}
    {Pi : ι → E → ℝ} {gi : ι → E → Met} {ei : ι → E → Phase}
    {P : E → ℝ} {g : E → Met} {e : E → Phase} {x : E}
    (h : Follow a m L Pi gi ei P g e x) (hk : 1 ≤ k) (hm : k + a + 4 ≤ m)
    {di : ι → E → Rates} {d : E → Rates} (hd : TendsCAt (k + 1 : ℕ) L di d x)
    (ho : (d x).normsOK) :
    ZoomPlot k L Pi gi
      (fun i y => read a (Pi i y) (gi i y) (ei i y))
      (fun i y => readSlots a (Pi i y) (gi i y) (ei i y) (di i y))
      P g (fun y => read a (P y) (g y) (e y))
      (fun y => readSlots a (P y) (g y) (e y) (d y)) x := by
  have hf := h.facts (by omega)
  have hm' : ((a + 5 : ℕ) : ℕ∞ω) ≤ m := Nat.cast_le.mpr (by omega)
  refine ⟨?_, ?_, ?_, h.tends_period.of_le (Nat.cast_le.mpr hm),
    hf.tends_read (by omega), hf.tends_slots (by omega) hd ho⟩
  · filter_upwards [hf.present_near, hf.rayReg,
      hd.contDiffAt.continuousAt.eventually ho.eventually] with y hp hr hdy
    exact (hp.ready (hr.mono hm') hdy).1
  · filter_upwards [hf.eventually_present, hf.eventually_rayReg,
      hd.tendsto.eventually ho.eventually] with y hp hr hdy
    exact (hp.ready (hr.mono hm') hdy).1
  · intro t
    obtain ⟨hr, he⟩ := h.present.ready (hf.rayReg.self_of_nhds.mono hm') ho
    rw [hr.toAligned.facts.pt, he]
    exact (hf.plot_all t).of_le (Nat.cast_le.mpr hm)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Frame
