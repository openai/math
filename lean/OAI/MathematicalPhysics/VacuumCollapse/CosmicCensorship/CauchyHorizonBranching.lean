module

public import OAI.MathematicalPhysics.VacuumCollapse.CosmicCensorship.Joint
public import Mathlib
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Proof
import all OAI.MathematicalPhysics.VacuumCollapse.CosmicCensorship.JointProof
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Future.Beacons
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorPathProof

/-!
# Branching across smooth and creased vacuum Cauchy horizons
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

open Set Filter Topology

namespace OAI.MathematicalPhysics.VacuumCollapse.CosmicCensorship

open SmoothBranching

attribute [-instance] LocallyConvexSpace.toPolynormableSpace CompleteLattice.toCompletePartialOrder

open SmoothBranching.Future
open scoped ContDiff Matrix Matrix.Norms.Elementwise

section

variable {N : Mfd 4}

/-- The same observers hear both emitters and cross the same horizon points.
Matching launch axes give identical jets at exit. Even independently chosen
parallel axes distinguish the branches except at locally finite times. -/
def BranchObservation (g : Lor N) (M : Set N) (σ : V 3 → N) (S J : Set N)
    (γ : Bool → ℝ → Tangent N) (E : Set N) (b : ℝ → Branch N) (l : Initial) : Prop :=
  let p := g.launch σ l
  ∃ T δ, 0 < δ ∧
    g.Cross S M J σ l T ∧ g.endTime M σ l = T ∧ Ico 0 T ⊆ g.life M p ∧ T ∉ g.life M p ∧
    (∀ k, g.Receives M σ (γ k) l T) ∧
    (∀ i, (b i).Ride g M S E p T δ) ∧
    ∀ i j, i ≠ j →
      (∀ v, Rest g p v → ∀ n,
        iteratedDeriv n ((b i).record p v) T = iteratedDeriv n ((b j).record p v) T) ∧
      (∀ e e', Axis (b i).X ((b i).observer p) e → Axis (b j).X ((b j).observer p) e' →
        ∀ t ∈ Ioo T (T + δ), ∀ᶠ s in 𝓝[≠] t,
          reading (b i).X ((b i).observer p) e s ≠ reading (b j).X ((b j).observer p) e' s)

/-- A continuum of maximal extensions and one open full-measure observer set. -/
def ObservableBranches (g : Lor N) (M : Set N) (σ : V 3 → N) (S J : Set N)
    (γ : Bool → ℝ → Tangent N) : Prop :=
  ∃ (E : Set N) (b : ℝ → Branch N) (L : Set Initial),
    M ⊂ E ∧ E ⊆ S ∧
    (∀ i, (b i).Valid g M σ E) ∧
    (Pairwise fun i j => ¬ Mutual (b i).X (b j).X) ∧
    Typical L ∧ ∀ l ∈ L, BranchObservation g M σ S J γ E b l

end

section

open SmoothBranching.Lor
variable {N : Mfd 4} {g : Lor N} {M : Set N} {r : ℕ} {σ : V 3 → N}

attribute [local instance] makeCurvatureAPI Connector.makeConnectAPI Connector.makeParallelAPI
  makeGeoAPI makeKAPI

-- Use a single placement and a single maximal enlargement per branch.
private theorem branches {P H S J : Set N} {h : Lor N} {B D : Set N} {F : Sky N}
    {a : Bool → ℝ} {γ : Bool → ℝ → Tangent N}
    (mg : g.MG M σ)
    (cf : CausalFacts r true g M σ P H S J h B D F a γ)
    (pl : Last.Placement g M σ P H S J h B D F) :
    ObservableBranches g M σ S J γ := by
  obtain ⟨_, experiments⟩ := pl.available
  obtain ⟨G, good, distinct, _, _, L, _, full, detects⟩ :=
    (pl.games experiments).1 ∅ countable_empty
  have typical : Typical L := ⟨full.1, full.2⟩

  -- Select maximal enlargements indexed by the reals.
  obtain ⟨e, Y, _, maxes, separation, _⟩ := distinct.exists_maximal
  let z (i : ℝ) := e ((), i)
  choose f enlarge using fun i => maxes ((), i)
  let b (i : ℝ) : Branch N := ⟨Y ((), i), f i, G.g (z i)⟩
  have ein i : (b i).X.Einstein 0 ∞ := (enlarge i).2.1
  have reg i : (b i).X.Regular ∞ := (ein i).toRegular

  -- Retention in these maximal enlargements
  have retains {p T δ} (win : Detects G p T δ) (i : ℝ) :
      Retains G p T δ (z i) (b i).X (b i).mark :=
    win.persists _ _ _ (reg i) (enlarge i).1
  have pair {i j : ℝ} (ne : i ≠ j) : ((), i) ≠ ((), j) :=
    fun eq => ne (congrArg Prod.snd eq)

  refine ⟨G.D, b, L, good.proper, good.subset, ?_,
    (fun _ _ ne => separation (pair ne)), typical, ?_⟩
  · intro i
    obtain ⟨l, hl⟩ := typical.nonempty
    obtain ⟨_, _, win, _⟩ := detects l hl
    exact {
      vacuum := ⟨(ein i).ricciFlat, (enlarge i).2.2.1⟩
      maximal := fun Z hZ => (enlarge i).2.2.2 Z hZ.einstein hZ.connected
      embedding := (retains win i).isoEmb
      proper := (retains win i).proper
      subextension := ⟨(good.einstein (z i)).ricciFlat, good.connected⟩
      agree := (good.agree (z i)).mono subset_union_left
      strong := good.strong (z i)
      past := good.past (z i)
      horizon := good.horizon_eq (z i) _ mg.cauchy
      inclusion := (enlarge i).1 }

  -- Now observe in every maximal enlargement.
  intro l hl
  unfold BranchObservation
  intro p
  obtain ⟨T, δ, win, _⟩ := detects l hl
  have cross := (pl.crosses _ _).mpr win.cross
  have exit i : (b i).X.g.Lives (b i).X.U ((b i).observer p) T :=
    (retains win i).crossing.lives ⟨cross.pos.le, (lt_add_of_pos_right _ win.pos).le⟩

  refine ⟨T, δ, win.pos, cross, win.end_time, win.life, win.exits,
    cf.receives _ _ (cf.cross _ _ cross), ?_, ?_⟩
  · intro i
    have rX := reg i
    exact {
      passage := win.crossing (z i)
      point := congrArg Tangent.base (win.common (z i)).1
      crossing := (retains win i).crossing
      carriage := Regular.carriage rX (exit i).base_mem
      rest := (retains win i).rest
      smooth := fun v => (Regular.smooth_tide rX _ ((b i).vector p v)).contDiffAt
        ((rX.two.isOpen_life _).mem_nhds (exit i)) }

  intro i j ne
  constructor
  · intro v _ n
    have limit (m : ℝ) := jet_limit mg.toRegular (b m) (retains win m).isoEmb (reg m)
      cross.pos win.life (exit m) v n
    exact tendsto_nhds_unique (limit i) (limit j)
  · intro axis axis' h₁ h₂ t ht
    obtain ⟨v, hv, eq⟩ := (retains win i).readback smoothFutures (reg i) win.cross win.pos h₁
    obtain ⟨w, hw, eq'⟩ := (retains win j).readback smoothFutures (reg j) win.cross win.pos h₂
    filter_upwards [win.finite _ _ (e.injective.ne (pair ne)) v w hv hw t ht,
      (isOpen_Ioo.eventually_mem ht).filter_mono nhdsWithin_le_nhds] with s hne hs
    exact fun same => hne ((eq hs).symm.trans (same.trans (eq' hs)))

end

namespace Visibility

/-! ## Round coordinates at future null infinity -/

open sph in
/-- Stereographic inverse as a point of the unit sphere. -/
def spherePoint {n : ℕ} (b : Bool) (y : V n) : Points n := ⟨param b y, by
  have hs : sign b * sign b = 1 := by
    cases b
    · exact (neg_one_mul (-1 : ℝ)).trans (neg_neg _)
    · exact one_mul _
  have hp : 0 < 1 + y ⬝ᵥ y :=
    add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg fun i _ => mul_self_nonneg (y i))
  have hf : factor y * (1 + y ⬝ᵥ y) = 2 := div_mul_cancel₀ _ hp.ne'
  delta param
  rw [dotProduct, Fin.sum_univ_castSucc]
  simp only [Fin.snoc_castSucc, Fin.snoc_last]
  change (factor y • y) ⬝ᵥ (factor y • y) + _ = _
  rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
  linear_combination factor y * hf + (factor y - 1)^2 * hs⟩

abbrev SkyLabels := ℝ × sph.Points 2

def coords (p q : SkyLabels) : V 3 :=
  vprod 1 2 ((fun _ => q.1), sph.proj (sph.side p.2) q.2.1)

def uncoords (p : SkyLabels) (y : V 3) : SkyLabels :=
  let u := (vprod 1 2).symm y
  (u.1 default, spherePoint (sph.side p.2) u.2)

def cylJac (M : Mfd 4) (f : SkyLabels → M) (q : SkyLabels) : Mat 4 3 :=
  (matCL 4 3).symm (fderiv ℝ (M.chart (f q) ∘ f ∘ uncoords q) (coords q q))

def cylCdOn (M : Mfd 4) (k : ℕ∞ω) (f : SkyLabels → M) (D : Set SkyLabels) : Prop :=
  ∀ x ∈ D, ContinuousWithinAt f D x ∧
    ∀ (p : SkyLabels) (q : M), sph.denom (sph.side p.2) x.2.1 ≠ 0 →
      f x ∈ (M.chart q).source →
      ContDiffWithinAt ℝ k (M.chart q ∘ f ∘ uncoords p) (uncoords p ⁻¹' D) (coords p x)

def round (x : sph.Points 2) : Mat 2 2 :=
  let A := (matCL 3 2).symm (fderiv ℝ (sph.param (sph.side x)) (sph.proj (sph.side x) x.1))
  Aᵀ * A

variable {N : Mfd 4}

attribute [-instance] PolynormableSpace.continuousSMul in
/-- The ordinary conformal boundary has a finite last Bondi time in every
direction. The endpoint is excluded. The clock is normalized by the
conformal gradient and the unit round metric. -/
structure LastCut (g h : Lor N) (M B P D : Set N) (Ω : N → ℝ)
    (e : SkyLabels → N)
    (cut : sph.Points 2 → ℝ) (clock : SkyLabels → ℝ) : Prop where
  continuous : Continuous cut
  last : Continuous (fun θ => clock (cut θ, θ))
  time : ∀ θ, (fun u => clock (u, θ)) '' Iio (cut θ) = Iio (clock (cut θ, θ))
  sub : B ⊆ D
  good : h.GoodOn D
  cd : ∀ x ∈ D, CdAt N line 2 Ω x
  conformal : ∀ x ∈ P, h.mat x = Ω x ^ 2 • g.mat x
  defining : ∀ x ∈ D, ∀ᶠ y in 𝓝 x, (y ∈ D ↔ 0 ≤ Ω y) ∧ (y ∈ P ↔ 0 < Ω y)
  extension : ∃ top : ℝ, (∀ θ, cut θ < top) ∧
    let U := {p : SkyLabels | p.1 < top}
    e '' U = D \ P ∧ IsEmbedding (U.domRestrict e) ∧ cylCdOn N 1 e U
  exhausts : ∀ p, Cau.Plus.Light g p → Ici 0 ⊆ g.life M p →
    ∃ u θ, u ≤ cut θ ∧ Tendsto (g.pos M p) atTop (𝓝 (e (u, θ)))
  frame :
    let D := {p : SkyLabels | p.1 < cut p.2}
    (Cau.Plus.Collar.mk g h Ω M B).Good ∧
      e '' D = B \ M ∧
      ∀ p ∈ D, let J := cylJac N e p
        (∀ v w : V 3, bil (h.mat (e p)) (J *ᵥ v) (J *ᵥ w) =
          bil (round p.2) ((vprod 1 2).symm v).2 ((vprod 1 2).symm w).2) ∧
        ∃ l > 0, HasDerivAt (fun u => clock (u, p.2)) l p.1 ∧
          h.mat (e p) *ᵥ J.col 0 = l • jac N line Ω (e p) 0

attribute [-instance] PolynormableSpace.continuousSMul in
/-- Along an escaping null ray, the affine lifetimes of transverse rays
converge to the remaining Bondi time divided by the positive scale of
the limiting velocity relative to the Bondi generator. -/
def AffineLimit (g : Lor N) (M : Set N) (e : SkyLabels → N)
    (cut : sph.Points 2 → ℝ) (clock : SkyLabels → ℝ) : Prop :=
  ∀ p, Cau.Plus.Light g p → Ici 0 ⊆ g.life M p →
  ∀ W : ℝ → V 4, Cau.Plus.Light g ⟨p.base, W 0⟩ → bil (g.mat p.base) p.vec (W 0) < 0 →
    N.ParallelOn g.mat (g.pos M p) W (Ici 0) →
    let w : ℝ → Tangent N := fun t => ⟨g.pos M p t, W t⟩
    ∃ u θ, u ≤ cut θ ∧ ∃ b > (0 : ℝ), ∃ l > (0 : ℝ),
      HasDerivAt (fun s => clock (s, θ)) l u ∧
      (let q : Tangent N := ⟨e (u, θ), (b / l) • (cylJac N e (u, θ)).col 0⟩
       let coord := Tangent.coord N (N.chart q.base)
       Tendsto (Tangent.base ∘ w) atTop (𝓝 q.base) ∧
         Tendsto (coord ∘ w) atTop (𝓝 (coord q))) ∧
      (∀ᶠ t in atTop, BddAbove (g.life M (w t))) ∧
      Tendsto (fun t => sSup (g.life M (w t))) atTop (𝓝 ((clock (cut θ, θ) - clock (u, θ)) / b))

/-- H is an embedded null cylinder up to and including the final cut.
The smooth passage retains exactly the generators other than star. -/
def HorizonCylinder (r : ℕ) (h : Lor N) (H J D : Set N) (Ω : N → ℝ)
    (last : Set N) : Prop :=
  ∃ (c : SkyLabels → N) (star : sph.Points 2),
    let U := {p : SkyLabels | p.1 ≤ 1}
    let V₀ := {p : SkyLabels | p.1 < 1}
    let V₁ := {p ∈ V₀ | p.2 ≠ star}
    H = c '' V₀ ∧ J = c '' V₁ ∧ D ∩ closure H = c '' U ∧
    IsEmbedding (U.domRestrict c) ∧ cylCdOn N 1 c U ∧
    cylCdOn N r c V₀ ∧ cylCdOn N ∞ c V₁ ∧
    (∀ p ∈ U, let A := cylJac N c p
      Function.Injective A.mulVec ∧ h.causal (c p) (vel N (fun t => c (t, p.2)) p.1) ∧
      ∀ v : V 3, bil (h.mat (c p)) (vel N (fun t => c (t, p.2)) p.1) (A *ᵥ v) = 0) ∧
    range (fun θ => c (1, θ)) = last ∧
    ∀ θ, (jac N line Ω (c (1, θ)) *ᵥ vel N (fun t => c (t, θ)) 1) 0 < 0

/-- First signals from either emitter reach the entire sky by complete
light rays. Their arrival times converge uniformly to the last cut. -/
def AllDirections (g h : Lor N) (M B : Set N) (e : SkyLabels → N)
    (cut : sph.Points 2 → ℝ) (clock : SkyLabels → ℝ) (a : ℝ) (γ : ℝ → Tangent N) : Prop :=
  ∃ arrival : ℝ → sph.Points 2 → ℝ,
    (∀ t ∈ Ioo a 0, ∀ θ,
      IsLeast {u | u < cut θ ∧ h.Causal B (γ t).base (e (u, θ))} (arrival t θ) ∧
      ∃ p : Tangent N, p.base = (γ t).base ∧ Cau.Plus.Light g p ∧
        Ici 0 ⊆ g.life M p ∧ Tendsto (g.pos M p) atTop (𝓝 (e (arrival t θ, θ)))) ∧
    ∀ ε : ℝ, 0 < ε → ∀ᶠ t in 𝓝[<] (0 : ℝ),
      ∀ θ, clock (cut θ, θ) - clock (arrival t θ, θ) ∈ Ioo 0 ε

end Visibility

open Visibility

private theorem restrictCylinder (N : Mfd 4) (k : ℕ∞ω)
    (e : SkyLabels → N) (U : Set SkyLabels)
    (cd : ∀ p ∈ U, CdAt (line ×ᵐ sph 2) N k e p) : cylCdOn N k e U := by
  intro x hx
  obtain ⟨cont, diff⟩ := cd x hx
  refine ⟨cont.mono (subset_univ _), fun p q hp hq => ?_⟩
  exact (diff p q ⟨⟨trivial, hp⟩, trivial⟩ hq).mono (preimage_mono (subset_univ _))

/-- The emitters wind in curvature, in particular reaching unbounded
curvature of either sign. Each can signal every point of the horizon. -/
def VisibleBranching (r : ℕ) : DevPred := fun N g M σ =>
  g.PastComplete M ∧ g.NoWeakTrap M ∧
  ∃ h B P D Ω e cut clock, LastCut g h M B P D Ω e cut clock ∧
    AffineLimit g M e cut clock ∧
    (∀ x ∈ M, h.Visible M B x ∧ g.Seen M x) ∧
    ∃ H S J, g.Passage r M σ P H ∧ g.Passage ∞ M σ S J ∧
      S ⊆ P ∧ S ∩ H = J ∧ g.Panels M J ∧
      HorizonCylinder r h H J D Ω (range (fun θ => e (cut θ, θ))) ∧
      ∃ (a : Bool → ℝ) (γ : Bool → ℝ → Tangent N),
        (∀ d, g.IsEmitter M true d (a d) (γ d) ∧
          (∀ t ∈ Ioo (a d) 0, ∀ y ∈ H, g.Chron P (γ d t).base y) ∧
          AllDirections g h M B e cut clock (a d) (γ d)) ∧
        ObservableBranches g M σ S J γ

/-- ADM four-momentum and decay of the data after mass subtraction. -/
def Asymptotics (d : Data) (m : ℝ) : Prop :=
  d.HasADM (tx m 0) ∧
  let f := fun x => d.h x - (1 + 2 * m / rad x) • 1
  ∀ j : ℕ, ∃ C R : ℝ, ∀ x, R ≤ rad x →
    rad x ^ (1.6 + (j : ℝ)) * ‖iteratedFDeriv ℝ j f x‖ ≤ C ∧
    rad x ^ (2.6 + (j : ℝ)) * ‖iteratedFDeriv ℝ j d.k x‖ ≤ C

/-- An open set of incoming gravitational radiation produces data in the same
Cauchy family. It contains a Hilbert cube of pulses with common pointwise
power, memory and positive ADM mass, and zero ADM momentum. The chosen
developments are pairwise inequivalent even up to constant rescaling. -/
def Incoming (u : Set Data) (X : Data → Last.Development) : Prop :=
  ∃ (k : ℕ) (s : Set News) (recover : News → Data),
    s.Nonempty ∧ News.OpenAtOrder k s ∧ News.PulseDense s ∧
    (∀ f ∈ s, recover f ∈ u ∧
      ∀ (N : Mfd 4) (g : Lor N) (M : Set N) (σ : V 3 → N),
        g.MG M σ → g.data σ = recover f → g.Retarded M f) ∧
    ∃ (m : ℝ) (F : News.Power.HilbertCube → News), 0 < m ∧ IsEmbedding F ∧
      (∃ R, ∀ t q, R ≤ |q 0| → F t q = 0) ∧
      (∀ t k w ε, 0 < ε → ∀ᶠ t' in 𝓝 t, News.Control k w (F t' - F t) ε) ∧
      (∀ t t', ∀ q ∈ NP.cyl, News.Power.power (F t) q = News.Power.power (F t') q) ∧
      (∀ t t', ∀ n ∈ News.sky, News.memory (F t) n = News.memory (F t') n) ∧
      (∀ t, F t ∈ s ∧ Asymptotics (recover (F t)) m) ∧
      Pairwise fun t t' =>
        let A := X (recover (F t))
        let B := X (recover (F t'))
        ¬ News.Power.Similar A.g A.M B.g B.M

/-- At each finite order r the full horizon is a null cylinder. Smooth
passage retains all but one generator. The same developments exhibit
observable branching and the quantitative last-cut law. -/
theorem fullyVisibleBranching :
    ∀ r : ℕ, r ≥ 100 → ∀ᶠ j : ℕ in atTop,
      ∃ (u : Set Data) (X : Data → Last.Development), WideOpen j u ∧ u.Nonempty ∧
        (∀ d ∈ u, let A := X d
          A.g.MG A.M A.σ ∧ A.g.data A.σ = d ∧ VisibleBranching r A.N A.g A.M A.σ) ∧
        Incoming u X := by
  intro r hr
  obtain ⟨_, hf, program⟩ := (programmableVisibility r hr).exists_of
  obtain ⟨s, hs, ha, hb⟩ := hf.exists_script
  obtain ⟨_, _, j₀, sweep⟩ := program s hs ha hb
  filter_upwards [eventually_ge_atTop j₀] with j hj
  obtain ⟨cat, hc⟩ := sweep j hj
  obtain ⟨⟨pos, _, mem, _⟩, _⟩ := hc.reference
  refine ⟨cat.wide, cat.dev, hc.wide_open, ⟨_, mem⟩, ?_, ?_⟩
  · intro d hd
    obtain ⟨mg, data, P, c, S, h, B, D, F, a, γ, story⟩ := hc.outcome d hd
    let g := (cat.dev d).g
    let M := (cat.dev d).M
    have cf := story.causal
    have sky := cf.sky
    have frame := sky.frame
    refine ⟨mg, data, story.complete, story.noTrap, h, B, P, D, F.Ω, F.e, F.cut B,
      F.bondi, ?_, ?_, fun x hx => ⟨story.visible x hx, (cf.intrinsic x hx).mp (story.visible x hx)⟩,
      c.image, S, c.good, cf.full, cf.smooth, cf.smaller, cf.retained, cf.panels,
      ?_, a, γ, fun d => ⟨cf.emitters d, (cf.signals d).reach, ?_⟩, branches mg cf story.placement⟩
    · refine ⟨sky.continuous_cut, sky.continuous_last,
        fun θ => frame.bondi_Iio (sky.cut_lt θ) θ,
        sky.sub, frame.good, frame.cd_Ω, frame.conformal, frame.local_mem,
        ⟨F.top, sky.cut_lt, frame.image, frame.emb, ?_⟩, ?_, story.further.canonical.good, ?_, ?_⟩
      · exact restrictCylinder _ _ _ _ frame.cd_e
      · intro p hp hl
        have hx := (show g.Lives M p 0 from hl (mem_Ici.mpr le_rfl)).base_mem
        obtain ⟨q, hq, ht⟩ := cf.exhausts p hx hp.1 hp.2.2 hp.2.1 hl
        obtain ⟨⟨v, θ⟩, hv, rfl⟩ := frame.image.symm ▸ hq
        refine ⟨v, θ, (sky.corner v hv θ).mp ?_, ht⟩
        apply mem_closure_of_tendsto ht
        filter_upwards [eventually_ge_atTop (0 : ℝ)] with t h
        exact (show g.Lives M p t from hl h).pos_mem
      · ext y
        constructor
        · rintro ⟨⟨v, θ⟩, hv, rfl⟩
          have lt := lt_trans hv (sky.cut_lt θ)
          exact ⟨(sky.face v lt θ).mpr hv,
            fun hm => (frame.e_mem (p := (v, θ)) lt).2 (sky.eq ▸ hm).2⟩
        · rintro ⟨hb, hm⟩
          have hp : y ∉ P := fun hy => hm (sky.eq.symm ▸ (show y ∈ B ∩ P from ⟨hb, hy⟩))
          obtain ⟨⟨v, θ⟩, hv, rfl⟩ := frame.image.symm ▸ (show y ∈ D \ P from ⟨sky.sub hb, hp⟩)
          exact ⟨(v, θ), (sky.face v hv θ).mp hb, rfl⟩
      · intro p hp
        have ht : p ∈ F.dom := lt_trans hp (sky.cut_lt p.2)
        exact ⟨frame.round p ht, F.lapse p, frame.lapse_pos p ht,
          frame.deriv_bondi p ht, frame.normalization p ht⟩
    · intro p hp hl W hw hneg hpar
      obtain ⟨u, θ, hu, b, hb, hw, hfin, ht⟩ := story.further.affine p hp hl W hw hneg hpar
      have hy : (u, θ) ∈ F.dom := hu.trans_lt (sky.cut_lt θ)
      exact ⟨u, θ, hu, b, hb, F.lapse (u, θ), frame.lapse_pos _ hy, frame.deriv_bondi _ hy,
        (Tangent.tendsto_iff _ ((cat.dev d).N.mem _)).mp hw, hfin, ht⟩
    · have cyl := story.cylinder
      refine ⟨c.e, c.star, rfl, rfl, story.nullEnd.closure_eq, cyl.embedding, ?_, ?_, ?_,
        fun p hp => ⟨cyl.immersion p hp, cyl.causal p hp, cyl.orthogonal p hp⟩,
        story.nullEnd.end_eq, story.nullEnd.transverse⟩
      · exact restrictCylinder _ _ _ _ cyl.cd
      · exact restrictCylinder _ _ _ _ cyl.regular
      · exact restrictCylinder _ _ _ _ (fun p hp => cyl.smooth p hp.1 hp.2)
    · have ar := cf.arrivals d
      refine ⟨fun t => F.first h B (γ d t).base, ?_, ?_⟩
      · intro t ht θ
        have light := ar.earlier t ht _ (.refl (ar.mem t ht)) θ
        obtain ⟨p, hx, hne, hc, hn, hl, he⟩ := light.light
        exact ⟨light.least, p, hx, ⟨hc, hn, hne⟩, hl, he⟩
      · intro ε hε
        filter_upwards [ar.gap_uniform ε hε, Ioo_mem_nhdsLT (cf.emitters d).neg] with t ht hi
        exact fun θ => ⟨ar.gap_pos t hi θ, ht θ⟩
  · obtain ⟨F, cube, recov, distinct⟩ := hc.cubes 0 0 (fun i => Fin.elim0 i)
    refine ⟨_, _, cat.recover, hc.incoming_nonempty, hc.incoming_open, hc.pulse, ?_, _, F, pos,
      cube.embedding, cube.support, cube.continuous, cube.power_eq, cube.memory_eq,
      fun t => ⟨(recov t).1, (recov t).2.2, (recov t).2.1⟩, distinct⟩
    intro f hf
    obtain ⟨wide, _, _, radiates⟩ := hc.recovered f hf
    exact ⟨wide, fun _ _ _ _ mg data => radiates mg data⟩

end OAI.MathematicalPhysics.VacuumCollapse.CosmicCensorship

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

open Future
open scoped ContDiff

/-! ## Smooth passage through a creased horizon -/

/-- A single continuum of maximal smooth vacuum extensions, distinguished by
each observer in a common open set of full measure. No two admit conformal
immersions in both directions. -/
def Branching : DevPred := fun N g M σ =>
  ∃ (X : (ℕ → Bool) → Region) (mark : ∀ i, N → (X i).M),
    (∀ i, (X i).Vacuum ∞ ∧ (X i).IsMaximal ∧
      g.IsoEmb (X i).g ∞ M (X i).U (mark i) ∧ mark i '' M ≠ (X i).U) ∧
    Pairwise (fun i j => ¬ Mutual (X i) (X j)) ∧
    ∃ S, Typical S ∧ ∀ l ∈ S, Observation g M (g.launch σ l) X mark

/-- In this second open family the whole horizon admits smooth passage,
including a crease. The initial slice is visible, but an open black region
forms. Each singular emitter can signal every horizon point. -/
theorem branchingThroughCreases :
    ∀ᶠ j : ℕ in atTop,
      ∃ u : Set Data, WideOpen j u ∧ u.Nonempty ∧ NewsConclusion u ∧
        ∀ d ∈ u, HasDev (fun _ g M σ =>
          g.PastComplete M ∧ (∀ x ∈ range σ, g.Seen M x) ∧
          (∃ T, IsOpen T ∧ T.Nonempty ∧ T ⊆ M ∧ ∀ x ∈ T, ¬ g.Seen M x) ∧
          Branching _ g M σ ∧
          ∃ P H, g.Passage ∞ M σ P H ∧ (∃ x, g.CreaseAt H x) ∧
            ∀ b, ∃ a γ, g.IsEmitter M false b a γ ∧
              ∀ t ∈ Ioo a 0, ∀ y ∈ H, g.Chron P (γ t).base y) d := by
  let _ := Lor.pathCalc
  obtain ⟨j₀, family⟩ := principalC
  filter_upwards [eventually_ge_atTop j₀] with j hj
  obtain ⟨u, hu, ne, dev, news⟩ := family j hj
  refine ⟨u, hu, ne, news, ?_⟩
  intro d hd
  obtain ⟨N, g, M, σ, mg, data, P, h, B, D, F, features⟩ := dev d hd
  obtain ⟨H, a, γ, S, J, facts, crease, vis, ⟨T, ho, hn, sub, dark⟩, _⟩ := features.causal
  obtain ⟨X, mark, maximal, pairwise, _, obs⟩ := features.future
  refine ⟨N, g, M, σ, mg, data, features.complete,
    fun x hx => (facts.intrinsic x (mg.cauchy.subset hx)).mp (vis x hx),
    ⟨T, ho, hn, sub, ?_⟩, ⟨X, mark, maximal, pairwise, obs⟩,
    P, H, facts.full, crease, fun b => ⟨a b, γ b, facts.emitters b, (facts.signals b).reach⟩⟩
  intro x hx seen
  obtain ⟨q, hq, path⟩ := (facts.intrinsic x (sub hx)).mpr seen
  exact dark x hx q hq (path.causal' fun y hy => facts.sky.frame.good.good y (facts.sky.sub hy))

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
