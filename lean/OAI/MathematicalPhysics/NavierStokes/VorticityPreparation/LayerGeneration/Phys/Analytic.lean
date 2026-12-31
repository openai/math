module

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LayerGeneration.Phys.Engine
public import OAI.Analysis.IncompressibleFlow.Vorticity.Families
public import OAI.Analysis.Calculus.JetBounds.CompositionDifference
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LayerGeneration.Phys.Transcript
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Normed.Operator.Prod
import Mathlib.Analysis.Complex.RemovableSingularity

/-!
# Holomorphy on success disks

Complex disks as a technical device for estimating along real
parameter intervals in the physical step.

* Chamber API at fixed scales: pointwise holomorphy, lifted also
  to BUC; keep track of the trace on the reals.
* Joint jets and secants from the Cauchy integral.
* Restore almost-real estimates on smaller disks (`Taper.restore`,
  a two-constants theorem).
-/

open OAI.Analysis.Calculus.JetBounds OAI.Analysis.IncompressibleFlow.Vorticity
open OAI.Analysis.PotentialTheory.BiotSavart OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

open Set Filter
open scoped ContDiff FastVector FastVorticity

namespace VorticityPreparation.LayerGeneration.Phys
open Chamber

section

variable {L a b r : ℝ} {p : TierBudgets} {n i : ℕ}

/-! ## Real trace -/

/-- Agreement of real and complex fields. -/
def Trace (I : Set ℝ) (f : VF ℝ) (g : VF ℂ) : Prop :=
  ∀ t ∈ I, g t = complexify (f t)

lemma curl_cast {f : R3 → R3} : curl (complexify f) = complexify (curl f) :=
  funext (curl_ofRealVec ℂ f)

namespace Trace

variable {I : Set ℝ} {f g : VF ℝ} {F G : VF ℂ}

lemma zero : Trace I 0 0 := fun _ _ => by funext x; simp [complexify]

lemma add (h : Trace I f F) (g' : Trace I g G) : Trace I (f + g) (F + G) :=
  fun t ht => by rw [Pi.add_apply, h t ht, g' t ht]; funext x; simp [complexify]

lemma mono (h : Trace I f F) {J} (hj : J ⊆ I) : Trace J f F := fun _ ht => h _ (hj ht)

lemma sub (h : Trace I f F) (g' : Trace I g G) : Trace I (f - g) (F - G) :=
  fun t ht => by rw [Pi.sub_apply, h t ht, g' t ht]; funext x; simp [complexify]

lemma curl (h : Trace I f F) : Trace I (curl ∘ f) (curl ∘ F) :=
  fun t ht => by simp only [Function.comp_apply, h t ht, curl_cast]

lemma bs (h : Trace I f F) : Trace I (biotSavart L ∘ f) (biotSavart L ∘ F) :=
  fun t ht => by simp only [Function.comp_apply, h t ht]; exact funext (biotSavart_ofRealVec ℂ L _)

lemma cross (h : Trace I f F) (g' : Trace I g G) :
    Trace I (fun t x => cross (f t x) (g t x)) (fun t x => cross (F t x) (G t x)) :=
  fun t ht => by dsimp; rw [h t ht, g' t ht]; exact funext fun _ => cross_ofRealVec _ _

lemma impulse [HolTheory] {ν : ℝ} {νc : ℂ} {m : R3 → R3} {mc : R3 → C3}
    (h : Trace (Icc a b) f F) (h' : Trace (Icc a b) g G) (hm : mc = complexify m)
    (hn : νc = ν) (hν : Visc (fun _ => ν) (Icc a b)) (hL : 0 < L) (hab : a ≤ b)
    (hf : CxRPer 2 L f (Icc a b)) (hg : CxRPer 2 L g (Icc a b)) (hr : SpatiallyPeriodic 2 L m) :
    Trace (Icc a b) (impulse L (fun _ => ν) f g a m) (impulse L (fun _ => νc) F G a mc) := by
  subst νc mc
  intro t ht
  refine Eq.trans ?_ (HolTheory.impulse_complex hL hab hν hf hg hr ht).symm
  exact impulse_congr (fun _ _ => rfl) (fun _ hu => h _ hu) (fun _ hu => h' _ hu) ht

end Trace

/-- Agreement on input. -/
structure Feed.Match (s : Feed ℝ L a) (c : Feed ℂ L a) (b : ℝ) : Prop where
  ν : c.ν = s.ν
  seed : c.seed = complexify s.seed
  q : Trace (Icc a b) s.q c.q

/-- Classical on the real side implies classical and agreement for
the same data in a complex chamber. -/
lemma Feed.Match.eq [ViscousTheory] {s : Feed ℝ L a} {c : Feed ℂ L a} {C : ℝ}
    (h : s.Match c b) (hs : s.Open p n b C) :
    c.Runs n b ∧ Trace (Icc a b) s.w c.w ∧ Trace (Icc a b) s.v c.v := by
  have := hs.order
  have hw := chamber_complex (k := n) (by ordfee) (by per_order) hs.pos hs.le hs.visc
    (hs.air.reg.of_le (by ordfee)) .zero (f := curl s.seed)
  have nu : EqOn c.νt (Complex.ofReal ∘ s.νt) (Icc a b) := fun _ _ => h.ν
  have q : EqOn c.q (complexify ∘ s.q) (Icc a b) := fun _ ht => h.q _ ht
  have zero : EqOn 0 (complexify ∘ 0) (Icc a b) := fun _ ht => Trace.zero _ ht
  have e : Trace (Icc a b) s.w c.w := by
    intro t ht
    refine Eq.trans ?_ (hw.2 hs.runs ht).symm
    unfold Feed.w
    rw [h.seed, curl_cast]
    exact chamber_congr nu q zero ht
  refine ⟨?_, e, h.q.add e.bs⟩
  unfold Feed.Runs
  rw [h.seed, curl_cast]
  exact (hw.1.mp hs.runs).congr nu q zero

/-- Agreement on inputs for a purification stage. -/
structure Gale.Match (s : Gale ℝ L a r) (c : Gale ℂ L a r) (b : ℝ) : Prop
    extends Feed.Match s.f c.f b where
  spec : c.spec = complexify s.spec
  pilot : c.pilot = complexify s.pilot
  act : c.act = complexify s.act

/-- Agreement on an impulse and its vorticity. -/
structure Cargo.Match (f : Cargo ℝ) (g : Cargo ℂ) (I : Set ℝ) : Prop where
  m : Trace I f.m g.m
  w : Trace I f.w g.w

/-- Match the Lie passengers first, then the Cartan passenger. -/
lemma Gale.Match.eq [KernelTheory] [ViscousTheory] [HolTheory]
    {s : Gale ℝ L a r} {c : Gale ℂ L a r}
    (h : s.Match c b) (hs : s.Open p n i b) :
    s.A.Match c.A (Icc r b) ∧ s.S.Match c.S (Icc a b) ∧ s.P.Match c.P (Icc r b) := by
  obtain ⟨-, hw, hv⟩ := h.toMatch.eq hs.feed
  have := hs.order
  have k : (2 : ℕ∞ω) ≤ n := by ordfee
  have u := hs.feed.regv.of_le k
  have hS : Trace (Icc a b) s.S.m c.S.m :=
    hv.impulse .zero h.spec h.ν hs.visc hs.pos hs.le u .zero
      ((hs.spec.slice (mem_univ a)).of_le k)
  have hP : Trace (Icc r b) s.P.m c.P.m :=
    (hv.mono hs.sub).impulse .zero h.pilot h.ν hs.wet.visc hs.pos hs.cut.2 (u.mono hs.sub)
      .zero ((hs.pilot.slice (mem_univ a)).of_le k)
  have hA : Trace (Icc r b) s.A.w c.A.w :=
    ((hw.sub hS.curl).mono hs.sub).sub hP.curl
  refine ⟨⟨?_, hA⟩, ⟨hS, hS.curl⟩, hP, hP.curl⟩
  have wx : CxRPer 2 L s.A.w (Icc r b) :=
    (hs.actEq.1.w.of_le (by ordfee)).cxRPer hs.pos isCompact_Icc
  have ux := wx.biotSavart hs.pos
  exact ((hv.mono hs.sub).sub hA.bs).impulse (hA.bs.cross hA) h.act h.ν hs.wet.visc
    hs.pos hs.cut.2 ((u.mono hs.sub).sub ux hs.pos) (ux.bil0 wx hs.pos .cross)
    ((hs.act.slice (mem_univ a)).of_le k)

/-! ## Holomorphy -/

variable {D : Set ℂ} {A : ℝ}

section

variable {I : Set ℝ}
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- Pointwise holomorphy of a family of snapshots. -/
def HP (D : Set ℂ) (f : ℂ → R3 → E) :=
  ∀ x, DifferentiableOn ℂ (fun z => f z x) D

/-- Pointwise holomorphy (time-parameterized). -/
def Hol (D : Set ℂ) (I : Set ℝ) (f : ℂ → ℝ → R3 → E) :=
  ∀ t ∈ I, HP D (fun z => f z t)

lemma Hol.zero : Hol D I (0 : ℂ → ℝ → R3 → E) :=
  fun _ _ _ => differentiableOn_const _

variable {f g : ℂ → ℝ → R3 → E}

lemma Hol.mono (h : Hol D I f) {J} (hs : J ⊆ I) : Hol D J f :=
  fun _ ht => h _ (hs ht)

lemma Hol.sub (h : Hol D I f) (k : Hol D I g) : Hol D I (f - g) :=
  fun t ht x => (h t ht x).sub (k t ht x)

lemma Hol.cross {f g : ℂ → VF ℂ} (h : Hol D I f) (k : Hol D I g) :
    Hol D I (fun z t x => cross (f z t x) (g z t x)) :=
  fun t ht x => ((crossCLM ℂ).differentiable.comp_differentiableOn (h t ht x)).clm_apply (k t ht x)

variable [NormedSpace ℝ E]

variable {c : Bool}

lemma Hol.field (h : Hol D I f) (hb : ∀ z ∈ D, Band c L I 2 (f z) A) :
    HolField D L I f :=
  ⟨fun z hz => (hb z hz).reg, ⟨A, fun z hz _ ht => (hb z hz).bc ht⟩, h⟩

lemma zeroField (hc : Clip L 2) :
    HolField D L I (0 : ℂ → ℝ → R3 → E) :=
  Hol.zero.field (fun _ _ => Band.zero (c := false) hc)

variable [CompleteSpace E] [SecondCountableTopology E] [HolTheory]

/-- Preserved by a spatial BUC-linear operation, such as curl. -/
lemma Hol.lin {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F]
    {S : (R3 → E) → R3 → F}
    (h : Hol D I f) (hD : IsOpen D) (hs : BUCLin ℂ n S)
    (hb : ∀ z ∈ D, Band c L I (0 + n) (f z) A) :
    Hol D I (fun z t => S (f z t)) := by
  intro t ht x z hz
  have p := (hb z hz).pos
  have hi := HolTheory.hol_toBUC hD p
    (fun z hz => (hb z hz).slice ht) (fun z hz => (hb z hz).bc ht) (h t ht)
  have hh := ((BUC.evalCLM ℂ x).comp (hs.lift 0)).differentiable.comp_differentiableOn hi
  refine (hh.congr (fun y hy => ?_)) z hz
  change S (f y t) x = S (toBUC (0 + n) (f y t)) x
  rw [((hb y hy).slice ht).coe_toBUC p]

/-- Invoke passenger holomorphy with high bounds. -/
lemma passengerHol {A' : ℝ}
    {B : (R3 → C3) → (R3 → E) → R3 → E}
    {ν : ℂ → ℝ → ℂ} {v : ℂ → VF ℂ}
    (hB : IsTransport B) (hD : IsOpen D) (hL : 0 < L) (hab : a ≤ b)
    (hν : HolVisc D (Icc a b) ν)
    (hv : HolField D L (Icc a b) v) (hf : HolField D L (Icc a b) f)
    (hg : ∀ z ∈ D, Band true L (Icc a b) 2 (g z) A')
    (he : ∀ z ∈ D, TransportEquation B (ν z) (v z) (f z) (g z) (Icc a b))
    (hi : HP D (fun z => g z a)) :
    Hol D (Icc a b) g :=
  HolTheory.passenger hB hD hL hab hν hv hf
    (fun z hz => (hg z hz).cont) he
    ⟨_, fun z hz => (hg z hz).bc (left_mem_Icc.mpr hab)⟩ hi

end

variable [HolTheory]
/-- Pointwise holomorphy of chamber inputs. -/
structure Feed.Holo (s : ℂ → Feed ℂ L a) (D : Set ℂ) (b : ℝ) : Prop where
  seed : HP D (fun z => (s z).seed)
  q : Hol D (Icc a b) (fun z => (s z).q)
  ν : DifferentiableOn ℂ (fun z => (s z).ν) D

namespace Feed

/-- Pass through the chamber on success disks. -/
lemma Holo.out {s : ℂ → Feed ℂ L a} (h : Holo s D b) (hD : IsOpen D) (h0 : D.Nonempty)
    (hs : ∀ z ∈ D, (s z).Open p n b A) :
    (∀ I, HolVisc D I (fun z => (s z).νt)) ∧
    Hol D (Icc a b) (fun z => (s z).w) ∧ Hol D (Icc a b) (fun z => (s z).v) := by
  obtain ⟨z, hz⟩ := h0
  have g := hs z hz
  have k := g.order
  have hn I : HolVisc D I (fun z => (s z).νt) :=
    ⟨fun z hz => (hs z hz).wet.visc,
      ⟨_, by payfund [], fun z hz _ _ => (hs z hz).wet.lower⟩,
      ⟨_, fun z hz _ _ => (hs z hz).wet.upper⟩, fun _ _ => h.ν⟩
  refine ⟨hn, HolTheory.active hD g.pos g.le (hn _)
    (h.q.field (fun z hz => (hs z hz).air.down 2))
    (zeroField (g.clip.down (by omega)))
    (fun z hz => (hs z hz).regw.of_le (by ordfee)) (fun z hz => (hs z hz).vorts) ?_ ?_⟩
  · exact ⟨L ^ 2 * A, fun z hz => by
      simp only [init]; exact ((hs z hz).initField.down 2).bc (mem_univ a)⟩
  · simp only [init]
    have hh : Hol D univ (fun z _ => (s z).seed) := fun _ _ => h.seed
    exact hh.lin hD .curl (fun z hz => (hs z hz).seed.down _) _ (mem_univ a)

end Feed

/-- Holomorphy on both fields. -/
structure Cargo.Holo (D : Set ℂ) (I : Set ℝ) (s : ℂ → Cargo ℂ) : Prop where
  m : Hol D I (fun z => (s z).m)
  w : Hol D I (fun z => (s z).w)

namespace Gale

/-- Holomorphy of stage inputs. -/
structure Holo (s : ℂ → Gale ℂ L a r) (D : Set ℂ) (b : ℝ) : Prop
    extends Feed.Holo (fun z => (s z).f) D b where
  spec : HP D (fun z => (s z).spec)
  pilot : HP D (fun z => (s z).pilot)
  act : HP D (fun z => (s z).act)

/-- Holomorphy of the three cargos on success disks. -/
lemma Holo.out [KernelTheory] [ViscousTheory]
    {s : ℂ → Gale ℂ L a r} (h : Holo s D b) (hD : IsOpen D) (h0 : D.Nonempty)
    (hs : ∀ z ∈ D, (s z).Sharp p n i b) :
    Cargo.Holo D (Icc r b) (fun z => (s z).A) ∧
    Cargo.Holo D (Icc a b) (fun z => (s z).S) ∧
    Cargo.Holo D (Icc r b) (fun z => (s z).P) := by
  obtain ⟨hn, hw, hv⟩ := h.toHolo.out hD h0 (fun z hz => (hs z hz).feed)
  obtain ⟨z, hz⟩ := h0
  have g := hs z hz
  have k := g.order
  have c2 := g.clip.down (n := 2) (by omega)
  -- Lie passengers.
  have hm := passengerHol .lieOne hD g.pos g.le (hn _)
    (hv.field (fun z hz => (hs z hz).fields.2.down 2)) (zeroField c2)
    (fun z hz => (hs z hz).ms.down 2) (fun z hz => (hs z hz).specEq.2.2.m)
    (by simpa only [initS] using h.spec)
  have hp := passengerHol .lieOne hD g.pos g.cut.2 (hn _)
    ((hv.mono g.sub).field (fun z hz => ((hs z hz).fields.2.mono g.sub).down 2)) (zeroField c2)
    (fun z hz => (hs z hz).mp.down 2) (fun z hz => (hs z hz).pilotEq.2.2.m)
    (by simpa only [initP] using h.pilot)
  have wm : Hol D (Icc a b) (fun z => (s z).S.w) :=
    hm.lin hD .curl (fun z hz => (hs z hz).ms.down _)
  have wp : Hol D (Icc r b) (fun z => (s z).P.w) :=
    hp.lin hD .curl (fun z hz => (hs z hz).mp.down _)
  -- Remaining vorticity by subtraction; then the Cartan impulse.
  have wa : Hol D (Icc r b) (fun z => (s z).A.w) :=
    ((hw.sub wm).mono g.sub).sub wp
  refine ⟨⟨?_, wa⟩, ⟨hm, wm⟩, hp, wp⟩
  have u := wa.lin hD (.biotSavart g.pos) (fun z hz => (hs z hz).wa.down _)
  exact passengerHol .lieOne hD g.pos g.cut.2 (hn _)
    (((hv.mono g.sub).sub u).field (fun z hz =>
      (((hs z hz).fields.2.mono g.sub).sub (hs z hz).wa.bs.rough).down 2))
    ((u.cross wa).field (fun z hz => ((hs z hz).wa.bs.cross (hs z hz).wa).down 2))
    (fun z hz => (hs z hz).ma.down 2) (fun z hz => (hs z hz).actEq.2.m)
    (by simpa only [initA] using h.act)

end Gale

end

/-! ## Cauchy integral -/

section

open Metric _root_.MeasureTheory Real
open scoped Topology

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {k : ℕ} {A r ρ u : ℝ}

section Cauchy

variable [NormedSpace ℂ F]

private lemma byCircle [FiniteDimensional ℝ E] {S : Set E} {f : E → F} {g : ℝ → E → F}
    (hS : IsOpen S) (hρ : 0 < ρ)
    (sg : ∀ θ, JetBoundOn k 1 ρ (g θ) S A)
    (mg : ∀ x ∈ S, Continuous (g · x))
    (eq : ∀ x ∈ S, (∫ θ in 0..2 * π, g θ x) = (2 * π * Complex.I) • f x) :
    JetBoundOn k 1 ρ f S A := by
  have sg' := jetOn_integral hS hρ
    (μ := volume.restrict (Ioc 0 (2 * π))) (integrable_const A) (.of_forall sg)
    (fun p hp => (mg p hp).aestronglyMeasurable)
  let b : ℂ := 2 * π * Complex.I
  intro p hp
  refine JetBoundAt.congr (((sg' p hp).const_smul b⁻¹).weaken ?_) ?_
  · simp [b]
    rw [max_eq_left (by positivity)]
    exact le_of_eq (by field_simp)
  · filter_upwards [hS.mem_nhds hp] with q hq
    rw [← intervalIntegral.integral_of_le (by positivity), eq q hq]
    exact (inv_smul_smul₀ (by simp [b]) _).symm

variable [CompleteSpace F]

/-- Joint jets inside a disk from spatial jets on its boundary and
pointwise holomorphy. No derivative loss if jet scale ≤ radius/4.
Write Cauchy's integral as a dominated integral of controlled jets. -/
lemma jointBall [FiniteDimensional ℝ E]
    {S : Set E} (hS : IsOpen S)
    {f : ℂ → E → F} {z : ℂ} (hρ : 0 < ρ) (hρr : ρ ≤ r / 4)
    (h : ∀ x ∈ S, DifferentiableOn ℂ (f · x) (closedBall z r))
    (j : ∀ w ∈ sphere z r, JetBoundOn k 1 ρ (f w) S A) :
    JetBoundOn k 1 ρ (Function.uncurry f) (ball z (r / 2) ×ˢ S) (4 * A) := by
  have hr : 0 < r := by linarith
  let c := circleMap z r
  let d := deriv c
  let g (θ : ℝ) (p : ℂ × E) := d θ • (c θ - p.1)⁻¹ • f (c θ) p.2
  have sz θ : dist (c θ) z = r := by simp [c, circleMap, dist_eq_norm, abs_of_pos hr]
  have mm θ : c θ ∈ closedBall z r := (sz θ).le
  have low θ {w} (hw : w ∈ ball z (r / 2)) : r / 2 ≤ ‖c θ - w‖ := by
    rw [← dist_eq_norm]
    linarith only [dist_triangle (c θ) w z, sz θ, mem_ball.mp hw]
  have cd : Continuous d := by
    change Continuous fun θ => deriv (circleMap z r) θ
    simp_rw [deriv_circleMap]
    exact (continuous_circleMap ..).mul continuous_const
  have sg θ : JetBoundOn k 1 ρ (g θ) (ball z (r / 2) ×ˢ S) (4 * A) := by
    rintro ⟨w, x⟩ ⟨hw, hx⟩
    have inv : JetBoundAt k 1 ρ (fun p : ℂ × E => (c θ - p.1)⁻¹) (w, x) (2 / (r / 2)) := by
      refine jetAt_inv_half (by fun_prop) (by positivity) (low θ hw) ?_
      let L := -ContinuousLinearMap.fst ℝ ℂ E
      simp_rw [sub_eq_neg_add]
      refine le_of_eq_of_le (jetSeminorm_add_const L.contDiff.contDiffAt _) ?_
      refine (jetSeminorm_clm L).trans ?_
      simpa [L, max_eq_right hρ.le] using (show ρ ≤ r / 2 / 2 by linarith)
    have sx := (j _ (sz θ) x hx).precomp (z := (w, x)) (ContinuousLinearMap.snd ℝ ℂ E)
      (mul_le_of_le_one_left hρ.le (ContinuousLinearMap.norm_snd_le ℝ ℂ E))
    refine ((inv.smul sx).const_smul (d θ)).weaken ?_
    simp [d, c, deriv_circleMap, abs_of_pos hr]
    exact le_of_eq (by field_simp; ring)
  have mg p (hp : p ∈ ball z (r / 2) ×ˢ S) : Continuous (g · p) := by
    refine cd.smul (.smul (.inv₀ (.sub (continuous_circleMap ..) continuous_const) ?_)
      ((h _ hp.2).continuousOn.comp_continuous (continuous_circleMap ..) mm))
    intro θ
    exact norm_pos_iff.mp (lt_of_lt_of_le (by positivity) (low θ hp.1))
  refine byCircle (isOpen_ball.prod hS) hρ sg mg fun p hp => ?_
  have eq := (h _ hp.2).circleIntegral_sub_inv_smul
    (ball_subset_ball (by linarith : r / 2 ≤ r) hp.1)
  refine Eq.trans ?_ eq
  unfold circleIntegral
  congr 1
  -- Align real actions (circleIntegral uses restriction of scalars).
  exact NormedSpace.ext <| funext fun a => funext fun v => (algebraMap_smul ℂ a v).symm

/-- Joint jet after restricting back to real parameters. -/
lemma reel {f : ℂ → R3 → F} {g : ℝ → R3 → E} (L : F →L[ℝ] E) (hL : ‖L‖ ≤ 1)
    (he : g =ᶠ[𝓝 u] (fun v x => L (f v x)))
    (hr : 0 < r)
    (h : ∀ x, DifferentiableOn ℂ (f · x) (closedBall (u : ℂ) r))
    (j : ∀ w ∈ closedBall (u : ℂ) r, JetBoundOn k 1 (r / 4) (f w) univ A) (x : R3) :
    JetBoundAt k 1 (r / 4) (Function.uncurry g) (u, x) (4 * A) := by
  let Q := Complex.ofRealCLM.prodMap (ContinuousLinearMap.id ℝ R3)
  have hQ : ‖Q‖ ≤ 1 :=
    Q.opNorm_le_bound zero_le_one (by simp [Q, Prod.norm_def])
  have jf := jointBall isOpen_univ (by positivity) le_rfl (fun y _ => h y)
    (fun _ hw => j _ (sphere_subset_closedBall hw)) (Q (u, x))
    ⟨mem_ball_self (by positivity), trivial⟩
  refine ((jf.precomp Q (mul_le_of_le_one_left (by positivity) hQ)).map_of_le_one L hL).congr ?_
  have l : Tendsto Prod.fst (𝓝 (u, x)) (𝓝 u) := continuous_fst.continuousAt
  exact (l.eventually he).mono fun _ hv => congrFun hv _

/-- Spatial jets for a secant. For nearby points use Cauchy on the
divided difference in the second endpoint. -/
lemma secBall {f : ℂ → R3 → F} {S : Set R3} {D : Set ℂ} {v : ℝ}
    (hρ : 0 < ρ) (hρr : ρ ≤ r / 4) (hS : IsOpen S)
    (h : ∀ x ∈ S, DifferentiableOn ℂ (f · x) D)
    (j : ∀ z ∈ D, JetBoundOn k 1 ρ (f z) S A)
    (hu : closedBall (u : ℂ) r ⊆ D) (hv : (v : ℂ) ∈ D) :
    JetBoundOn k 1 ρ ((v - u)⁻¹ • (f v - f u)) S (8 * A / r) := by
  intro x hx
  have hr : 0 < r := by linarith
  have z := j _ (hu (mem_closedBall_self hr.le))
  have ha := (z x hx).nonneg
  by_cases vu : v = u
  · rw [vu, sub_self (f _), smul_zero]
    exact JetBoundAt.zero.weaken (by positivity)
  by_cases near : (v : ℂ) ∈ ball (u : ℂ) (r / 2)
  · let g w y := dslope (fun z => f z y) (u : ℂ) w
    have d y (hy : y ∈ S) : DifferentiableOn ℂ (g · y) (closedBall (u : ℂ) r) :=
      (Complex.differentiableOn_dslope (closedBall_mem_nhds _ hr)).2 ((h y hy).mono hu)
    have b w (hw : w ∈ sphere (u : ℂ) r) : JetBoundOn k 1 ρ (g w) S (r⁻¹ * (A + A)) := by
      have wn : ‖w - u‖ = r := by simpa [mem_sphere, dist_eq_norm] using hw
      have ne : w ≠ (u : ℂ) := sub_ne_zero.mp (norm_pos_iff.mp (wn.symm ▸ hr))
      simp only [g, dslope_of_ne _ ne, slope_def_module]
      exact (((j _ (hu (sphere_subset_closedBall hw))).sub z).const_smul _).weaken
        (by rw [norm_inv, wn])
    have s := (jointBall hS hρ hρr d b ((v : ℂ), x) ⟨near, hx⟩).slice_right
    have ne : (v : ℂ) ≠ u := by exact_mod_cast vu
    have cast (t : ℝ) (y : F) : (t : ℂ) • y = t • y := algebraMap_smul ℂ t y
    simp only [Function.uncurry, g, dslope_of_ne _ ne, slope_def_module, ← Complex.ofReal_sub,
      ← Complex.ofReal_inv, cast] at s
    exact s.weaken (le_of_eq (by ring))
  · have lo : r / 2 ≤ ‖v - u‖ := by
      rwa [mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, not_lt] at near
    exact ((((j _ hv).sub z) x hx).const_smul _).weaken (by pay [lo, ha, hr])

end Cauchy

/-! ## From joint jets to variations -/

variable {f : Fam E} {t : ℝ} {S : Set R3}

/-- Joint jet supplies the parameter Taylor estimate also in spatial jets. -/
lemma Shot.of_joint {c : Course}
    (h : ∀ u, c.hits u → ∀ x ∈ S,
      JetBoundAt (c.k + 2) 1 1 (fun p : ℝ × R3 => f p.1 t p.2) (u, x) A)
    (cost : (c.k + 2 : ℝ) ^ 2 * A ≤ c.A) : Shot c f t S := by
  let g (p : ℝ × R3) := f p.1 t p.2
  have easy u (hu : c.hits u) x (hx : x ∈ S) : JetBoundAt c.k 1 1 g (u, x) c.A := by
    refine ((h u hu x hx).order (by omega)).weaken (le_trans ?_ cost)
    exact le_mul_of_one_le_left (h u hu x hx).nonneg (one_le_pow₀ (by linarith))
  have diff u (hu : c.hits u) x (hx : x ∈ S) :
      ∀ᶠ y in 𝓝 x, HasDerivAt (fun a => f a t y) (fderiv ℝ g (u, y) (1, 0)) u := by
    have d := (h u hu x hx).smooth.of_le (show (1 : ℕ∞ω) ≤ (c.k + 2 : ℕ) by ordfee)
    filter_upwards [(tendsto_const_nhds.prodMk_nhds tendsto_id).eventually
      (d.eventually (by decide))] with y hy
    change ContDiffAt ℝ 1 g (u, y) at hy
    have inc : HasDerivAt (fun a : ℝ => (a, y)) (1, 0) u :=
      (hasDerivAt_id' u).prodMk (hasDerivAt_const u y)
    exact (hy.differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt u inc
  refine ⟨?_, ?_, ?_, fun u _ => easy u⟩
  · exact fun u hu x hx => (easy u hu x hx).slice_right
  · intro u hu x hx
    have j : JetBoundAt (c.k + 1) 1 1 g (u, x) A := (h u hu.1 x hx).order (by omega)
    have v := j.dir one_pos (1, 0)
    simp [Prod.norm_def] at v
    refine (v.slice_right.weaken (le_trans ?_ cost)).congr ?_
    · exact mul_le_mul_of_nonneg_right (by nlinarith) j.nonneg
    · exact (diff u hu.1 x hx).mono fun _ hy => hy.deriv
  · intro u z hu hz x hx
    have seg : JetBoundOn (c.k + 2) 1 1 g (segment ℝ (u, x) (z, x)) A := by
      rintro _ ⟨a, b, ha, hb, e, rfl⟩
      rw [show a • (u, x) + b • (z, x) = (a • u + b • z, x) from
        Prod.ext rfl (by simp [← add_smul, e])]
      exact h _ (abs_le.mpr (convex_Icc _ _ (abs_le.mp hu.1) (abs_le.mp hz) ha hb e)) _ hx
    have lift (v : ℝ) : jetSeminorm c.k 1 1 (fun y => (v, y)) x ≤ 1 := by
      refine (jetSeminorm_prodMk contDiffAt_const contDiffAt_id).trans ?_
      simp; exact jetSeminorm_id.trans (by norm_num)
    have jd : jetNorm c.k 1 1 (fun y => (z, y) - (u, y)) x ≤ |z - u| := by
      simp [Prod.mk_sub_mk, Prod.norm_def]
    have v := seg.comp_rem one_pos (by fun_prop) (by fun_prop) (lift u) (lift z) jd
    simp only [max_self, rpow_one, div_one, sq_abs] at v
    refine (v.weaken (mul_le_mul_of_nonneg_right cost (sq_nonneg _))).congr ?_
    filter_upwards [diff u hu.1 x hx] with y hy
    rw [show (z, y) - (u, y) = (z - u) • ((1, 0) : ℝ × R3) by ext <;> simp, map_smul, ← hy.deriv]
    rfl

end

/-!
## Tapering the chord disks

On a chamber success prefix the holomorphic estimate needn't be as sharp
as the real one on the diameter. The two-constants theorem recovers an
almost-real estimate on a smaller disk. We use a fixed shrink ratio; it
can be extremely small and still leave final disk large enough. This is
crucial when paying card entrance costs by real estimates in purification,
rather than needing a purification analysis in complex formulation.

Also assigns the weakening exponential precision for exterior tails at
stages indexed by the same margin counter.
-/

open Metric Complex

namespace Taper

/-- Upper half-disk barrier polynomial. -/
private def wall (z : ℂ) := z * z - 2 * I * z

private lemma wall_re (z : ℂ) : (wall z).re = ‖z‖ ^ 2 + 2 * z.im * (1 - z.im) := by
  rw [wall, ← normSq_eq_norm_sq, normSq_apply]
  simp; ring

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {A B : ℝ} {z : ℂ} {f : ℂ → E}

private lemma upper (hB : 1 ≤ B)
    (hd : DifferentiableOn ℂ f (closedBall 0 1))
    (hall : ∀ y ∈ closedBall 0 1, ‖f y‖ ≤ A * B)
    (hreal : ∀ y ∈ closedBall 0 1, y.im = 0 → ‖f y‖ ≤ A)
    (hz : z ∈ closedBall 0 1) (hi : 0 ≤ z.im) :
    ‖f z‖ ≤ A * B ^ (3 * ‖z‖) := by
  let U := closedBall (0 : ℂ) 1 ∩ {y | 0 ≤ y.im}
  have hc : IsClosed U := isClosed_closedBall.inter (isClosed_le continuous_const continuous_im)
  have ha := (norm_nonneg _).trans (hreal 0 (mem_closedBall_self zero_le_one) rfl)
  let g := fun y : ℂ => exp (-(↑(Real.log B) * wall y)) • f y
  -- Upper half-disk: after division the bound on the diameter wins,
  -- since the wall is nonnegative there and ≥ 1 on the semicircle.
  have eq y : ‖g y‖ = ‖f y‖ / B ^ (wall y).re := by
    rw [Real.rpow_def_of_pos (by positivity)]
    simp [g, norm_smul, norm_exp, Real.exp_neg, div_eq_inv_mul]
  have hg : DiffContOnCl ℂ g U := by
    have hu : DifferentiableOn ℂ g U :=
      DifferentiableOn.smul (by unfold wall; fun_prop) (hd.mono inter_subset_left)
    exact ⟨hu, by rw [hc.closure_eq]; exact hu.continuousOn⟩
  have hfront : ∀ y ∈ frontier U, ‖g y‖ ≤ A := by
    intro y hy
    rw [eq, div_le_iff₀ (by positivity)]
    obtain ⟨hyb, hyi⟩ := hc.frontier_subset hy
    change 0 ≤ y.im at hyi
    rcases hyi.eq_or_lt with h | h
    · refine (hreal _ hyb h.symm).trans (le_mul_of_one_le_right ha (Real.one_le_rpow hB ?_))
      simp [wall_re, ← h]
    · have hb : ‖y‖ = 1 := by
        refine (mem_closedBall_zero_iff.mp hyb).eq_or_lt.resolve_right fun hl => ?_
        apply hy.2
        rw [mem_interior_iff_mem_nhds]
        exact inter_mem (closedBall_mem_nhds_of_mem (mem_ball_zero_iff.mpr hl))
          (continuous_im.continuousAt (Ici_mem_nhds h))
      refine (hall _ hyb).trans (mul_le_mul_of_nonneg_left (Real.self_le_rpow_of_one_le hB ?_) ha)
      rw [wall_re, hb]; nlinarith only [hb, h, im_le_norm y]
  have bound := norm_le_of_forall_mem_frontier_norm_le (isBounded_closedBall.subset inter_subset_left)
    hg hfront (z := z) (subset_closure ⟨hz, hi⟩)
  rw [eq, div_le_iff₀ (by positivity)] at bound
  refine bound.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hB ?_) ha)
  -- Wall only costs O(‖z‖) at the target.
  rw [wall_re]
  nlinarith only [mem_closedBall_zero_iff.mp hz, im_le_norm z, norm_nonneg z, hi]

private lemma unit (hB : 1 ≤ B)
    (hd : DifferentiableOn ℂ f (closedBall 0 1))
    (hall : ∀ y ∈ closedBall 0 1, ‖f y‖ ≤ A * B)
    (hreal : ∀ y ∈ closedBall 0 1, y.im = 0 → ‖f y‖ ≤ A)
    (hz : z ∈ closedBall 0 1) :
    ‖f z‖ ≤ A * B ^ (3 * ‖z‖) := by
  rcases le_total 0 z.im with h | h
  · exact upper hB hd hall hreal hz h
  have hn : MapsTo (fun y : ℂ => -y) (closedBall 0 1) (closedBall 0 1) :=
    fun y hy => by simpa [mem_closedBall] using hy
  simpa only [Function.comp_apply, neg_neg, norm_neg] using
    upper hB (hd.comp (by fun_prop) hn) (fun _ hy => hall _ (hn hy))
      (fun _ hy hi => hreal _ (hn hy) (by simp [hi])) (hn hz) (by simpa)

open Purify Purify.Executive

/-- Complex chord domain shrinks each stroke. -/
def rad (i : ℕ) : ℝ := (((2 : ℝ) ^ 128) ^ (i + 1))⁻¹

/-- Union along the chord; we don't have to sacrifice real endpoints. -/
def disk (i : ℕ) : Set ℂ := ⋃ u : ℝ, ⋃ (_ : |u| ≤ 0.88), ball (u : ℂ) (rad i)

variable {p : TierBudgets} {i j : ℕ}

lemma pos : 0 < rad i := by unfold rad; positivity

lemma anti : Antitone rad := by
  intro i j h
  rw [rad, rad]
  gcongr; norm_num

lemma rad_bound : rad i ≤ 0.01 :=
  (anti (Nat.zero_le _)).trans (by norm_num [rad])

lemma shrink (h : i < j) : rad j ≤ rad i / 2 ^ 128 := by
  apply (anti (show i + 1 ≤ j by omega)).trans
  unfold rad
  rw [pow_succ, mul_inv, div_eq_mul_inv]

lemma lower (h : i ≤ points p) : p.D ^ (1e-7 : ℝ) ≤ rad i := by
  have hstep : (2 : ℝ) ^ Purify.count p ≤ p.D ^ (-1e-12 : ℝ) :=
    (pow_le_pow_left₀ (by positivity) Tuned.hard_lo _).trans Tuned.hard_run
  apply le_trans _ (anti h)
  rw [rad, pow_succ, points, mul_comm 20, pow_mul, ← pow_mul 2, mul_comm 128, pow_mul]
  payfund [hstep, show 0 < (2 : ℝ) ^ Purify.count p by positivity]

lemma ball_subset {u : ℝ} (h : |u| ≤ 0.88) : ball (u : ℂ) (rad i) ⊆ disk i :=
  subset_iUnion₂_of_subset u h subset_rfl

lemma diskMono (h : i ≤ j) : disk j ⊆ disk i :=
  iUnion₂_subset fun _ hu => (ball_subset_ball (anti h)).trans (ball_subset hu)

lemma isOpen_disk : IsOpen (disk i) := isOpen_iUnion fun _ => isOpen_iUnion fun _ => isOpen_ball

lemma nonempty : (disk i).Nonempty :=
  ⟨_, ball_subset (u := 0) (by norm_num) (mem_ball_self pos)⟩

lemma bounded (h : z ∈ disk i) : ‖z‖ ≤ 1 := by
  obtain ⟨u, hu, hz⟩ := mem_iUnion₂.mp h
  exact (norm_le_norm_sub_add z u).trans (by
    rw [← dist_eq_norm, norm_real, Real.norm_eq_abs]
    linarith [mem_ball.mp hz, @rad_bound i])

/-- Restore almost-real estimates. -/
lemma restore {M : ℝ} (hij : i < j)
    (hd : DifferentiableOn ℂ f (disk i))
    (hall : ∀ z ∈ disk i, ‖f z‖ ≤ M * p.E ^ 20)
    (hreal : ∀ u : ℝ, (u : ℂ) ∈ disk i → ‖f u‖ ≤ M)
    (hz : z ∈ disk j) :
    ‖f z‖ ≤ M * p.D ^ (-0.0001 : ℝ) := by
  obtain ⟨u, hu, hdz⟩ := mem_iUnion₂.mp hz
  let R := rad i / 2
  have hR : 0 < R := div_pos pos (by norm_num)
  let g := fun y : ℂ => y * R + u
  have hg : MapsTo g (closedBall 0 1) (disk i) := by
    intro y hy
    apply ball_subset hu
    simp only [g, mem_ball, dist_eq_norm, add_sub_cancel_right, norm_mul,
      norm_real, Real.norm_of_nonneg hR.le]
    pay [hR, @pos i, mem_closedBall_zero_iff.mp hy, show R = rad i / 2 from rfl]
  let y := (z - u) / R
  have ny : ‖y‖ ≤ 2 / 2 ^ 128 := by
    rw [show ‖y‖ = dist z (u : ℂ) / R by simp [y, dist_eq_norm, abs_of_pos hR]]
    pay [mem_ball.mp hdz, shrink hij, @pos i, show R = rad i / 2 from rfl]
  have hy : y ∈ closedBall 0 1 := mem_closedBall_zero_iff.mpr (ny.trans (by norm_num))
  have hM := (norm_nonneg _).trans (hreal u (ball_subset hu (mem_ball_self pos)))
  have he : z = g y := by
    have hR' : (R : ℂ) ≠ 0 := by exact_mod_cast hR.ne'
    simp [g, y, hR']
  have h1 : 1 ≤ p.E ^ 20 := by payfund []
  rw [he]
  refine (unit h1 (hd.comp (by unfold g; fun_prop) hg)
    (fun _ hx => hall _ (hg hx)) ?_ hy).trans (mul_le_mul_of_nonneg_left ?_ hM)
  · intro x hx hi
    have hr : ((g x).re : ℂ) = g x := by apply Complex.ext <;> simp [g, hi]
    simpa only [Function.comp_apply, hr] using hreal (g x).re (by rw [hr]; exact hg hx)
  · apply (Real.rpow_le_rpow_of_exponent_le h1 (show 3 * ‖y‖ ≤ 1e-30 by linarith only [ny])).trans
    payfund []

/-! ## Expenditure scale for weak exterior estimates -/

/-- Weak error allowed after a stroke (or at entrance). -/
def err (p : TierBudgets) (i : ℕ) : ℝ :=
  Real.exp (i * p.tierBudget 10000) / p.bond 19000

lemma err_pos : 0 < err p i := div_pos (Real.exp_pos _) (p.pos _)

lemma err_floor : (p.bond 19000)⁻¹ ≤ err p i := by
  unfold err
  payfund [Real.one_le_exp_iff.mpr (mul_nonneg (Nat.cast_nonneg i) (p.pos 10000).le)]

lemma err_step (h : i < j) : p.tierBudget 299900 * err p i ≤ err p j := by
  unfold err
  have hle : (1 : ℝ) + i ≤ j := by exact_mod_cast (show 1 + i ≤ j by omega)
  have hm := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hle (p.pos 10000).le)
  rw [add_mul, one_mul, Real.exp_add, ← p.bond_eq] at hm
  payfund [hm]

lemma err_cap (h : i ≤ points p) : err p i ≤ (p.bond 18000)⁻¹ := by
  have hi : (i : ℝ) ≤ 20 * p.tierBudget 2 := by
    rw [points] at h
    have := mul_le_mul_of_nonneg_left (Tuned.tiny_count (p := p)) (by norm_num : (0 : ℝ) ≤ 20)
    exact le_trans (by exact_mod_cast h) this
  unfold err
  payfund [p.bond_eq 11000, Real.exp_le_exp.mpr
    (show i * p.tierBudget 10000 ≤ p.tierBudget 11000 by payfund [hi])]

end Taper
end VorticityPreparation.LayerGeneration.Phys

end

end OAI.MathematicalPhysics.NavierStokes
