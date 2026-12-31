module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ChamberPersistence.Parametrix
import OAI.Analysis.IncompressibleFlow.Vorticity.Chamber.SpeedJetTheory

/-!
# Sampling the weather and testing the limit

The sampling ultrafilter in `Base.Limit` has a useful universality.
We may hold the actual loads in gaps of samples, pass the resulting
movies through pointwise ultralimits, and test them against concurrently
held model winds. Although tests can be chosen after seeing the limit,
they are covered as well by the ultrafilter. Modification sets are
small, so the model-side comparison `stays` applies.

We hold the *difference* from nominal ambient at base order. The extra
clearance margin sweeps over the little delay incurred in the rough
wind estimates.

* `Tape` — pointwise-in-time compactness of one vorticity coefficient.
  Needs only Lip time cost through values (`Range`) and higher-order
  bounds on slices (`Stock`). `plays`: passes the equation in the limit
  (see `IncompressibleFlow.Vorticity.Limit.RescaledLimit` on recording for DCT).
* Combine records of three tapes. All coefficients of the velocity
  then pass at each t over samples containing t (`wind₀` etc.).
  Pass all equations and readings except those involving the external
  choice of a wind. Summary: `reels`.
* Check the held loads (`admits`) and that they are usable in passing to
  the limit (`near`). The wind tests survive sampling (`target`), and so
  are checked in the limit (`overlay`).
* Thus we can read all overlays for the *same* limiting movie.
-/

open OAI.Analysis.Calculus.JetBounds OAI.Analysis.Calculus.RightDerivative
open OAI.Analysis.Fourier.RectangularTorus OAI.Analysis.IncompressibleFlow.Vorticity
open OAI.Analysis.PotentialTheory.BiotSavart OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section

namespace PressureFeedback.ChamberPersistence.ML

open ChamberPackets Set _root_.MeasureTheory Chamber Filter Limit
open ChamberPackets.VX (Schedule Movie Loadout)
open ChamberPackets.RN (Wind)
open scoped ContDiff FastVector Topology

@[expose] public section

variable {p : CostBounds} (s : Schedule) (c : Camera p) (f : Staff)

/-- BRC version of the chamber result. -/
def Right : Prop :=
  ∀ {l R d}, VX.Eligible s c f (W p) l → Registered s c f R d →
    ∃ n, VX.Revealed p s (W p) l n ∧ d.Of s n ∧ Captures s c f l n ∧ ReadsR s c f l R n

end

variable {p : CostBounds} {s : Schedule} {c : Camera p} {f : Staff}

/-! ## Movie limits -/

section

lemma limit_jet {ι : Type*} {l : Filter ι} [l.NeBot] {k : ℕ}
    {U : ι → R3 → R3} {u : R3 → R3} {S : Set R3} {D : ℝ}
    (hu : ToBC k l U u) (hj : ∀ᶠ i in l, JetBoundOn k 1 1 (U i) S D) :
    JetBoundOn k 1 1 u S D := by
  obtain ⟨w, z, ht, he, rfl⟩ := hu
  intro x hx
  refine ⟨z.contDiff.contDiffAt, ?_⟩
  rw [← zero_add D, ← dist_self z]
  apply ge_of_tendsto ((tendsto_const_nhds.dist ht).add_const D)
  filter_upwards [he, hj] with i hi hj
  rw [← hi] at hj
  exact jetNorm_le_add.trans (add_le_add (z.djet_le (w i) x) (hj _ hx).le)

structure Tape (p : CostBounds) (s : Schedule) (U : Set ℝ → Wind) (u : Wind)
    (r : Record s.I) : Prop where
  bounds : ∀ᶠ K in samples s.I,
    PathBound 8 s.L s.I (p.big 928.9) (p.big 930) (U K)
  div : ∀ᶠ K in samples s.I, ∀ t ∈ s.I, coordDivergence (U K t) = 0
  cx : CxPer 8 s.L u s.I
  view : ∀ t ∈ s.I, ToBC 8 r.basis (U · t) (u t)

lemma tape (hL : 0 < s.L) {U V : Set ℝ → Wind}
    (h : ∀ᶠ K in samples s.I, CxPer ∞ s.L (U K) s.I ∧
      VX.Stock p s (U K) ∧ Range p s (U K) (V K)) :
    ∃ u r, Tape p s U u r := by
  have hb : ∀ᶠ K in samples s.I,
      PathBound 8 s.L s.I (p.big 928.9) (p.big 930) (U K) := by
    filter_upwards [h] with K hk
    refine ⟨fun t ht => (hk.1.slice t ht).of_le (nat_le_infty _),
      fun t ht => ?_, fun t ht v hv x => ?_⟩
    · have ht' := (hk.1.slice t ht).of_le (show (20 : ℕ) ≤ (∞ : ℕ∞ω) from nat_le_infty 20)
      exact (ht'.bcNorm_mono hL (by decide : 8 + 1 ≤ 20)).trans (hk.2.1.cost t ht)
    · rw [dist_eq_norm, Real.dist_eq]
      have hj : SpatiallyPeriodic (4 : ℕ) s.L (U K t - U K v) :=
        ((hk.1.slice t ht).sub (hk.1.slice v hv)).of_le (nat_le_infty _)
      exact (hj.jetOn hL x trivial).norm_le.trans (hk.2.2.varies t ht v hv)
  obtain ⟨hc, r, ht⟩ := still_path hL hb
  exact ⟨_, r, hb, h.mono (fun _ hk => hk.2.1.div), hc, ht⟩

namespace Tape

variable {U : Set ℝ → Wind} {u : Wind} {r : Record s.I} {t : ℝ}

lemma mono (h : Tape p s U u r) {r' : Record s.I} (hr : r'.basis ≤ r.basis) :
    Tape p s U u r' :=
  ⟨h.bounds, h.div, h.cx, fun t ht => (h.view t ht).mono hr⟩

lemma all (h : Tape p s U u r) (ht : t ∈ s.I) :
    ToBC 8 (samples s.I) (U · t) (u t) :=
  (h.view _ ht).mono r.sub

lemma atVisit (h : Tape p s U u r) (ht : t ∈ s.I) :
    ToBC 8 (r.visit t) (U · t) (u t) :=
  (h.view _ ht).mono (r.visit_le t)

lemma eq (h : Tape p s U u r) (ht : t ∈ s.I) {v}
    (he : ∀ᶠ K in samples s.I, U K t = v) :
    u t = v :=
  funext fun x => tendsto_nhds_unique ((h.all ht).apply x)
    (tendsto_const_nhds.congr' (he.mono fun _ he => congrFun he.symm x))

lemma range (h : Tape p s U u r) {V : Set ℝ → Wind} {v}
    (hv : ∀ t ∈ s.I, ToBC 8 (r.visit t) (V · t) (v t))
    (he : ∀ᶠ K in samples s.I, Range p s (U K) (V K)) :
    Range p s u v where
  vort t ht := le_of_tendsto ((h.all ht).of_le (by decide)).cost
    (he.mono fun K hk => hk.vort t ht)
  vel t ht := le_of_tendsto (((hv t ht).mono (r.samples_visit ht)).of_le (by decide)).cost
    (he.mono fun K hk => hk.vel t ht)
  varies t ht w hw := le_of_tendsto (((h.all ht).sub (h.all hw)).of_le (by decide)).cost
    (he.mono fun K hk => hk.varies t ht w hw)

/-- Passage forwards through an equation. The derivative on the right
only has to converge at each `t` over visits, so even though `plays`
is stated for an arbitrary approximating RHS we can actually use
it: load coefficients will agree eventually over samples containing `t`.
-/
lemma plays (h : Tape p s U u r) {F : Set ℝ → Wind} {g : Wind}
    (he : ∀ᶠ K in samples s.I, HasDtR (U K) (F K) s.I)
    (hg : ∀ t ∈ s.I, ToBC 0 (r.visit t) (F · t) (g t)) :
    Plays s u g := by
  refine ⟨h.cx, ?_, ?_⟩
  · intro t ht
    refine funext fun x =>
      tendsto_nhds_unique (((h.all ht).lin .coordDivergence (j := 0) (by decide)).apply x)
        (tendsto_const_nhds.congr' ?_)
    exact h.div.mono fun _ hk => congrFun (hk t ht).symm x
  · intro t ht x
    exact r.integral le_rfl (fun w hw => (h.view w hw).apply x)
      (fun w hw => (hg w hw).apply x) (he.mono fun _ hk => hk x)
      (h.bounds.mono fun _ hk _ ht _ hw => hk.lip _ ht _ hw x) ht

end Tape

/-- Moment estimates, including their Lipschitz constants, pass
directly; no convergence of time derivatives needed here. -/
lemma tracks (hL : 0 < s.L) {U : Set ℝ → Wind} {u : Wind} {D : ℝ}
    (hu : ∀ t ∈ s.I, ToBC 0 (samples s.I) (U · t) (u t))
    (he : ∀ᶠ K in samples s.I, Tracks s (U K) D) :
    Tracks s u D := by
  have hm (φ) (hφ : Probe s φ) t (ht : t ∈ s.I) :
      Tendsto (fun K => samplePair s.L (U K t) (φ t)) (samples s.I)
        (𝓝 (samplePair s.L (u t) (φ t))) :=
    ((hu t ht).bil
      (ToBC.const hL ((hφ.smooth t ht).of_le (nat_le_infty 0)))
      (.bilin (dotCLM ℝ)) (j := 0) le_rfl le_rfl).box hL
  constructor
  · intro φ hφ t ht
    exact le_of_tendsto (hm φ hφ t ht).abs (he.mono fun _ h => h.size φ hφ t ht)
  · intro φ hφ t ht w hw
    exact le_of_tendsto ((hm φ hφ t ht).sub (hm φ hφ w hw)).abs
      (he.mono fun _ h => h.lip φ hφ t ht w hw)

variable {l : Loadout} {J : Set ℝ → Loadout}
variable {n : Movie} {N : Set ℝ → Movie} {d : RN.Start} {r : Record s.I}

/-- Load approximant converges at each t over samples containing t. -/
structure Near (r : Record s.I) (A : Set ℝ → Load) (a : Load) : Prop where
  ν : ∀ t ∈ s.I, Tendsto (fun K => (A K).ν t) (r.visit t) (𝓝 (a.ν t))
  σ : ∀ t ∈ s.I, Tendsto (fun K => (A K).σ t) (r.visit t) (𝓝 (a.σ t))
  H : ∀ t ∈ s.I, ToBC 8 (r.visit t) (fun K => (A K).H t) (a.H t)

structure NearAll (s : Schedule) (J : Set ℝ → Loadout) (l : Loadout) : Prop where
  base (r : Record s.I) : Near r (fun K => (J K).A) l.A
  fst (r : Record s.I) : Near r (fun K => (J K).A₁) l.A₁
  snd (r : Record s.I) : Near r (fun K => (J K).A₂) l.A₂

/-- Conclusions to pass. -/
structure Projection (s : Schedule) (c : Camera p) (f : Staff)
    (d : RN.Start) (l : Loadout) (n : Movie) : Prop where
  shown : VX.Revealed p s (W p) l n
  starts : d.Of s n
  cap : Captures s c f l n

open Chamber.RHS

lemma Tape.rate {U : Set ℝ → Wind} {u : Wind} (h : Tape p s U u r)
    {A a} (ha : Near r A a)
    {V : Set ℝ → Wind} {v : Wind}
    (hv : ∀ t ∈ s.I, ToBC 8 (r.visit t) (V · t) (v t)) (t) (ht : t ∈ s.I) :
    ToBC 0 (r.visit t) (fun K => rhs (A K) (V K) (U K) t) (rhs a v u t) :=
  (((h.atVisit ht).lin (.coordLaplacian ℝ) (j := 0) (by decide)).smul (ha.ν t ht)).sub
    ((hv t ht).bil (h.atVisit ht) .lieTwo (by decide) (by decide))

/-! ## A common record -/

structure Copy (s : Schedule) (c : Camera p) (f : Staff)
    (d : RN.Start) (J : Set ℝ → Loadout) (l : Loadout)
    (N : Set ℝ → Movie) (n : Movie) (r : Record s.I) : Prop where
  period : 0 < s.L
  loads : NearAll s J l
  event : ∀ᶠ K in samples s.I, Projection s c f d (J K) (N K)
  base : Tape p s (fun K => (N K).w) n.w r
  fst : Tape p s (fun K => (N K).w₁) n.w₁ r
  snd : Tape p s (fun K => (N K).w₂) n.w₂ r

lemma copy (hL : 0 < s.L) (hl : NearAll s J l)
    (he : ∀ᶠ K in samples s.I, Projection s c f d (J K) (N K)) :
    ∃ n r, Copy s c f d J l N n r := by
  obtain ⟨u, r, hu⟩ := tape hL (he.mono fun _ h =>
    ⟨h.shown.quadratic.cx, h.shown.stock, h.cap.base⟩)
  obtain ⟨v, q, hv⟩ := tape hL (he.mono fun _ h =>
    ⟨h.shown.quadratic.cx₁, h.shown.first, h.cap.first⟩)
  obtain ⟨w, t, hw⟩ := tape hL (he.mono fun _ h =>
    ⟨h.shown.quadratic.cx₂, h.shown.second, h.cap.second⟩)
  obtain ⟨p, a, b, c⟩ := r.join q t
  exact ⟨⟨u, v, w⟩, p, hL, hl, he, hu.mono a, hv.mono b, hw.mono c⟩

namespace Copy

variable [KernelTheory]
variable (h : Copy s c f d J l N n r)
include h

lemma wind {A a} (ha : Near r A a) (t) (ht : t ∈ s.I) :
    ToBC 8 (r.visit t) (fun K => vel s.L (A K) (N K).w t) (vel s.L a n.w t) :=
  (ha.H t ht).add (((h.base.atVisit ht).biotSavart h.period).smul (ha.σ t ht))

lemma wind₀ (t) (ht : t ∈ s.I) :
    ToBC 8 (r.visit t) (fun K => vel s.L (J K).A (N K).w t)
      (vel s.L l.A n.w t) :=
  h.wind (h.loads.base _) _ ht

lemma wind₁ (t) (ht : t ∈ s.I) :
    ToBC 8 (r.visit t) (fun K => first s (J K) (N K) t) (first s l n t) :=
  (h.wind (h.loads.fst _) _ ht).add
    (((h.fst.atVisit ht).biotSavart h.period).smul ((h.loads.base _).σ t ht))

lemma wind₂ (t) (ht : t ∈ s.I) :
    ToBC 8 (r.visit t) (fun K => second s (J K) (N K) t) (second s l n t) :=
  ((h.wind (h.loads.snd _) _ ht).add
      (((h.snd.atVisit ht).biotSavart h.period).smul ((h.loads.base _).σ t ht))).add
    (((h.fst.atVisit ht).biotSavart h.period).smul ((h.loads.fst _).σ t ht))

lemma reel (hab : s.a ≤ s.b) : Reel s l d n := by
  have a := h.loads.base r
  have b := h.loads.fst r
  have c := h.loads.snd r
  constructor
  · exact h.base.plays (h.event.mono fun _ e => dt₀ e.shown.quadratic.toSol)
      (h.base.rate a h.wind₀)
  · exact h.fst.plays (h.event.mono fun _ e => dt₁ e.shown.quadratic.toLinearized)
      (fun t ht => (h.fst.rate a h.wind₀ t ht).add (h.base.rate b h.wind₁ t ht))
  · exact h.snd.plays (h.event.mono fun _ e => dt₂ e.shown.quadratic)
      (fun t ht => (h.snd.rate a h.wind₀ t ht).add
        ((h.fst.rate b h.wind₁ t ht).add (h.base.rate c h.wind₂ t ht)))
  · have ha := left_mem_Icc.mpr hab
    exact ⟨h.base.eq ha (h.event.mono fun _ e => e.starts.base),
      h.fst.eq ha (h.event.mono fun _ e => e.starts.first),
      h.snd.eq ha (h.event.mono fun _ e => e.starts.second)⟩

lemma picture (hs : ∀ t ∈ s.I, SpatiallyPeriodic 1 s.L (s.w t))
    (ha : ∀ t ∈ s.I, SpatiallyPeriodic 1 s.L (s.H t)) :
    Picture s c f l.A n.w := by
  have he := h.event.mono fun _ e => e.cap.picture
  have hu t (ht : t ∈ s.I) := (h.base.all ht).of_le (by decide : 1 ≤ 8)
  have hw t (ht : t ∈ s.I) :
      ToBC 1 (samples s.I) (fun _ => s.w t) (s.w t) :=
    ToBC.const h.period (hs _ ht)
  constructor
  · intro t ht x
    exact le_of_tendsto ((((hu _ ht).sub (hw _ ht)).apply x).norm)
      (he.mono fun _ e => e.vorticity t ht x)
  · intro t ht
    exact le_of_tendsto (((hu _ ht).biotSavart h.period).sub ((hw _ ht).biotSavart h.period)).cost
      (he.mono fun _ e => e.induced t ht)
  · intro t ht
    have hv := ((h.wind₀ t ht).mono (r.samples_visit ht)).of_le (by decide : 1 ≤ 8)
    have hn : ToBC 1 (samples s.I) (fun _ => nominal s t) (nominal s t) :=
      (ToBC.const h.period (ha t ht)).add ((hw t ht).biotSavart h.period)
    exact limit_jet (hv.sub hn) (he.mono fun _ e => e.velocity t ht)
  · exact tracks h.period (fun t ht => ((hu t ht).sub (hw t ht)).of_le zero_le_one)
      (he.mono fun _ e => e.moment)

lemma captures (hs : ∀ t ∈ s.I, SpatiallyPeriodic 1 s.L (s.w t))
    (ha : ∀ t ∈ s.I, SpatiallyPeriodic 1 s.L (s.H t)) :
    Captures s c f l n := by
  refine ⟨h.base.range h.wind₀ (h.event.mono fun _ e => e.cap.base),
    h.fst.range h.wind₁ (h.event.mono fun _ e => e.cap.first),
    h.snd.range h.wind₂ (h.event.mono fun _ e => e.cap.second), ?_,
    h.picture hs ha⟩
  intro t ht x hx hr
  have he := h.event.mono fun _ e => e.cap.tails t ht x hx hr
  exact ⟨le_of_tendsto ((h.base.all ht).apply x).norm (he.mono fun _ e => e.1),
    le_of_tendsto ((h.fst.all ht).apply x).norm (he.mono fun _ e => e.2.1),
    le_of_tendsto ((h.snd.all ht).apply x).norm (he.mono fun _ e => e.2.2)⟩

end Copy

lemma reels [KernelTheory] (hab : s.a ≤ s.b) (hL : 0 < s.L)
    (hs : ∀ t ∈ s.I, SpatiallyPeriodic 1 s.L (s.w t))
    (ha : ∀ t ∈ s.I, SpatiallyPeriodic 1 s.L (s.H t))
    (hl : NearAll s J l)
    (he : ∀ᶠ K in samples s.I, Projection s c f d (J K) (N K)) :
    ∃ n, Reel s l d n ∧ Captures s c f l n ∧ ∀ t ∈ s.I,
      ToBC 8 (samples s.I) (fun K => (N K).w₁ t) (n.w₁ t) ∧
      ToBC 8 (samples s.I) (fun K => first s (J K) (N K) t) (first s l n t) := by
  obtain ⟨n, r, h⟩ := copy hL hl he
  exact ⟨n, h.reel hab, h.captures hs ha, fun t ht =>
    ⟨h.fst.all ht, (h.wind₁ t ht).mono (r.samples_visit ht)⟩⟩

end

/-! ## Loading -/

/-- Sampled variation load. -/
def grab (K : Set ℝ) (b : Load) :=
  Load.mk (b.ν ∘ peg K) (b.σ ∘ peg K) (b.H ∘ peg K)

/-- Sampled base load. -/
def start (s : Schedule) (K : Set ℝ) (b : Load) :=
  Load.mk (b.ν ∘ peg K) (b.σ ∘ peg K) (s.H + (b.H - s.H) ∘ peg K)

def capture (s : Schedule) (l : Loadout) (K : Set ℝ) : Loadout :=
  ⟨start s K l.A, grab K l.A₁, grab K l.A₂⟩

variable [p.Ready] (h : Panel s c f)
include h

lemma zones {S} (hs : IsCompact S) :
    ∀ᶠ K in samples s.I, ∀ t ∈ s.I, VX.buffer p f S 1 t ⊆ VX.buffer p f S 2 (peg K t) := by
  have hc := (show IsCompact s.I from isCompact_Icc).prod hs
  obtain ⟨δ, hd, hy⟩ := Metric.uniformContinuousOn_iff.mp
    (hc.uniformContinuousOn_of_continuous ((Y_cx h.toModel).continuousOn.mono
      (prod_mono_right (subset_univ S)))) (1 / p.a 286) (by spend [])
  filter_upwards [sample_of h.ab, sample_peg_near h.ab δ hd] with K hk hp t ht
  rintro y ⟨x, hx, he⟩
  have hdist := hy (peg K t, x) ⟨hk.time ht, hx⟩ (t, x) ⟨ht, hx⟩ (by
    rw [Prod.dist_eq]
    exact max_lt (hp t ht) (by simpa using hd))
  refine ⟨x, hx, ?_⟩
  rw [dist_comm] at hdist
  rw [← dist_eq_norm] at he ⊢
  exact (dist_triangle y _ _).trans ((add_le_add he hdist.le).trans_eq (by ring))

lemma cost {k F D} (hc : Cost s c f k F D) :
    ∀ᶠ K in samples s.I, VX.SpaceCost s c f k (F ∘ peg K) D := by
  obtain ⟨g, hg, hs⟩ := hc
  have hw : IsCompact c.work := isCompact_closedBall ..
  have hz : IsCompact (c.e '' c.C 1000) := h.ok.compact.image h.ok.e.continuous
  filter_upwards [sample_of h.ab, zones h hw, zones h hz, sample_cxRPer_infty h.ab h.pos hg]
    with K hk hw hz hc
  exact ⟨_, hc, fun _ ht => hs.gevrey _ (hk.time ht),
    fun t ht x hx => hs.rough _ (hk.time ht) x (hw t ht hx),
    fun _ ht => hs.outer _ (hk.time ht),
    fun t ht x hx => hs.tiny _ (hk.time ht) x (hz t ht hx)⟩

lemma weather {b} (hb : Weather s c f b) :
    ∀ᶠ K in samples s.I, VX.Climate s c f (W p) (start s K b) := by
  have hc : Climate s (b.H - s.H) := fun k =>
    (hb.H k).sub ((h.ambient.of_le (nat_le_infty k)).measPer h.pos measurableSet_Icc) h.pos
  filter_upwards [sample_of h.ab, sample_brcOn h.ab hb.ν, sample_brcOn h.ab hb.σ,
      sample_cxRPer_infty h.ab h.pos hc, cost h hb.ambient] with K hk hn hs hc ha
  refine ⟨⟨⟨hn, hs, h.ambient.add hc h.pos⟩, ?_⟩, ?_,
    fun _ ht => hb.speed _ (hk.time ht), fun _ ht => hb.visc _ (hk.time ht)⟩
  · intro t ht
    funext x
    let u := peg K t
    have hu : u ∈ s.I := hk.time ht
    have hf := ((hb.H 1).slice _ hu).smooth.differentiable (by simp) x
    have hd w hw := (h.ambient.slice w hw).smooth.differentiable (by simp) x
    change coordDivergence (fun x => s.H t x + (b.H u x - s.H u x)) x = 0
    rw [coordDivergence_op.add (hd t ht) (hf.fun_sub (hd u hu)),
      coordDivergence_op.sub hf (hd u hu), h.div _ ht, hb.div _ hu, h.div _ hu]
    simp
  · change VX.SpaceCost _ _ _ _ (s.H + _ - s.H) _
    rwa [add_sub_cancel_left]

lemma variation {b} (hb : Variation s c f b) :
    ∀ᶠ K in samples s.I, VX.Rider s c f (grab K b) := by
  filter_upwards [sample_of h.ab, sample_brcOn h.ab hb.ν, sample_brcOn h.ab hb.σ,
      sample_cxRPer_infty h.ab h.pos hb.H, cost h hb.ambient] with K hk hn hs hc ha
  exact ⟨⟨⟨hn, hs, hc⟩, fun _ ht => hb.div _ (hk.time ht)⟩,
    ha, fun _ ht => hb.speed _ (hk.time ht), fun _ ht => hb.visc _ (hk.time ht)⟩

lemma target {b g} (hb : Target s c f b g) :
    ∀ᶠ K in samples s.I, TargetR s c f (grab K b) (g ∘ peg K) := by
  filter_upwards [sample_of h.ab, testWind h.toModel hb.model, cost h hb.ambient]
    with K hk hm ha
  exact ⟨hm, fun _ ht => hb.visc _ (hk.time ht), fun _ ht => hb.speed _ (hk.time ht), ha⟩

variable {l : Loadout}

lemma admits (hl : Admits s c f l) :
    ∀ᶠ K in samples s.I, VX.Eligible s c f (W p) (capture s l K) := by
  filter_upwards [weather h hl.base, variation h hl.first, variation h hl.second]
    with K ha hb hc using ⟨⟨by spend [], by spend []⟩, ha, hb, hc⟩

lemma near_grab (r : Record s.I) {b} (hb : Proper s b) :
    Near r (fun K => grab K b) b where
  ν t _ := tendsto_const_nhds.congr' ((r.peg t).mono fun _ hk => congrArg b.ν hk.symm)
  σ t _ := tendsto_const_nhds.congr' ((r.peg t).mono fun _ hk => congrArg b.σ hk.symm)
  H t ht := ToBC.of_eq h.pos ((hb.H 8).slice t ht)
    ((r.peg t).mono fun _ hk => congrArg b.H hk)

lemma near (hl : Admits s c f l) : NearAll s (capture s l) l := by
  refine ⟨fun r => ?_, fun r => near_grab h r hl.first.toProper,
    fun r => near_grab h r hl.second.toProper⟩
  have g := near_grab h r hl.base.toProper
  refine ⟨g.ν, g.σ, fun t ht => ToBC.of_eq h.pos ((hl.base.H 8).slice t ht) ?_⟩
  filter_upwards [r.peg t] with K hk
  change s.H t + (l.A.H (peg K t) - s.H (peg K t)) = _
  rw [hk, add_sub_cancel]

/-! ## Model wind and wave -/

variable [KernelTheory] [Z.RatesCZ p]

lemma wave_limit (hm : Models s c f)
    {π g} (hp : Impulse c π) (hg : TestWind p s g) (t) :
    ToBC 0 (samples s.I) (fun K => wave s f (model c f π (g ∘ peg K)) t)
      (wave s f (model c f π g) t) := by
  have hk : ∀ᶠ K in samples s.I, TestWind p s (g ∘ peg K) :=
    (testWind h.toModel hg).mono fun _ he => he.test h.pos
  have hw g (hg : TestWind p s g) :=
    ((hm.plays hp hg).strip.wave_per h.toModel t).of_le (nat_le_infty 0)
  refine ToBC.of_uniform h.pos (hw g hg) (hk.mono fun _ => hw _) ?_
  refine Metric.tendstoUniformly_iff.mpr fun ε hε => ?_
  obtain ⟨δ, hd, hstay⟩ := stays h.toModel _ (half_pos hε)
  filter_upwards [hk, swap g hd] with K hk hd x
  rw [dist_eq_norm]
  exact (hstay (hm.plays hp hg) (hm.plays hp hk) hg hk hd t x).trans_lt (half_lt_self hε)

lemma overlay (hm : Models s c f)
    {U V : Set ℝ → Wind} {u v : Wind} {π g}
    (hp : Impulse c π) (hg : TestWind p s g)
    (hu : ∀ t ∈ s.I, ToBC 0 (samples s.I) (U · t) (u t))
    (hv : ∀ t ∈ s.I, ToBC 0 (samples s.I) (V · t) (v t))
    (he : ∀ᶠ K in samples s.I,
      Overlay s c f (U K) (V K) (g ∘ peg K) (model c f π (g ∘ peg K))) :
    Overlay s c f u v g (model c f π g) := by
  have hw := wave_limit h hm hp hg
  constructor
  · intro t ht x
    exact le_of_tendsto ((((hu t ht).biotSavart h.pos).sub ((hw t).biotSavart h.pos)).apply x).norm
      (he.mono fun _ e => e.induced t ht x)
  · intro t ht x hx
    have hpeg : ToBC 0 (samples s.I) (fun K => g (peg K t)) (g t) :=
      ToBC.of_eq h.pos ((hg.climate 0).slice t ht)
        ((always_peg ht).mono fun _ => congrArg g)
    exact le_of_tendsto (((hv t ht).sub (hpeg.add ((hw t).biotSavart h.pos))).apply x).norm
      (he.mono fun _ e => e.velocity t ht x hx)
  · exact tracks h.pos (fun t ht => (hu t ht).sub (hw t)) (he.mono fun _ e => e.moment)

/-! ## Conclusion -/

/-- Extension principle. Given compatibility across all the BRC targets,
obtain measurable movies compatible across all measurable targets.
Actual Taylor dependence can then be recovered from `Reel`. -/
public lemma passToLimit (hm : Models s c f) (hr : Right s c f)
    {R d} (hl : Admits s c f l) (hd : Registered s c f R d) :
    ∃ n, Reel s l d n ∧ Captures s c f l n ∧ Reads s c f l R n := by
  have hex : ∀ᶠ K in samples s.I, ∃ n,
      Projection s c f d (capture s l K) n ∧ ReadsR s c f (capture s l K) R n := by
    filter_upwards [admits h hl] with K hk
    obtain ⟨n, hn, ho, hc, hread⟩ := hr hk hd
    exact ⟨n, ⟨hn, ho, hc⟩, hread⟩
  have : Nonempty Movie := ⟨⟨0, 0, 0⟩⟩
  obtain ⟨S, hS, hall⟩ := eventually_iff_exists_mem.mp hex
  choose! N hN hread using hall
  obtain ⟨n, hn, hc, ht⟩ := reels h.ab h.pos
    (fun t _ => (omega_per h.toModel t).of_le (nat_le_infty 1))
    (fun t ht => (h.ambient.slice t ht).of_le (nat_le_infty 1))
    (near h hl) (N := N) (mem_of_superset hS fun K => hN K)
  refine ⟨n, hn, hc, ?_⟩
  intro r π g hp hg
  refine overlay h hm (U := fun K => r • (N K).w₁)
    (V := fun K => r • first s (capture s l K) (N K)) hp.impulse hg.model
    (fun t hm => ((ht t hm).1.smul tendsto_const_nhds).of_le (by decide))
    (fun t hm => ((ht t hm).2.smul tendsto_const_nhds).of_le (by decide)) ?_
  filter_upwards [hS, target h hg] with K hk ht
  exact hread K hk hp ht

end PressureFeedback.ChamberPersistence.ML

end

end OAI.MathematicalPhysics.NavierStokes
