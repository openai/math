module

public import OAI.NumberTheory.Langlands.BlochKato.SW.Extract
public import OAI.NumberTheory.Langlands.BlochKato.Cal.Hearing
import OAI.NumberTheory.Langlands.BlochKato.Cal.Exposure.ExposureLaw
import OAI.NumberTheory.Langlands.BlochKato.Tone.ToneContinuous
import OAI.Probability.Langlands.Cov.Invariance
import OAI.NumberTheory.Langlands.BlochKato.Cal.Hears

/-!
# Reactions give monitor and rates

Per phase space, at a spot satisfying hearing and for any soft temperature
request, the chart reading has a radial derivative and its matrix satisfies
the monitor tests. Also the routine to assemble calm representatives given
radials at every spot.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.SW

open _root_.MeasureTheory Filter Cal Probability.Langlands.Cov _root_.Matrix
open scoped Classical Topology ComplexOrder Norms.Frobenius _root_.OAI.NumberTheory.Langlands.Matrix.Norms.Frobenius
open EN Lab Assay
open scoped RealInnerProductSpace

section

variable {I V : Type} {U : UFrame I} {Ω : I → Type}
  [∀ i, MeasurableSpace (Ω i)] {μ : ∀ i, Measure (Ω i)}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {f : V → ∀ i, Ω i → ℝ}

structure Radial (f : V → ∀ i, Ω i → ℝ) (w : U.Spot μ) (R : V) : Prop where
  concave (x) : ConcaveOn ℝ Set.univ (fun t : ℝ => w.eval (f (t • x)))
  deriv (x) : HasDerivAt (fun t : ℝ => w.eval (f (t • x))) ⟪R,x⟫ 0

lemma radial_zero (w : U.Spot μ) (h : ∀ x, w.eval (f x) = 0) : Radial f w 0 := by
  constructor <;> simp only [h, inner_zero_left]
  · exact fun _ => concaveOn_const _ convex_univ
  · exact fun _ => hasDerivAt_const ..

lemma rates_replace {g r : ∀ i, Ω i → V} (h : U.Rates μ f g) (hc : Calm r)
    (e : ∀ w : U.Spot μ, w.eval r = w.eval g) : U.Rates μ f r :=
  ⟨h.tame,hc.tame,h.concave,fun w _ => by rw [e]; exact h.deriv w _⟩

lemma answer [FiniteDimensional ℝ V] {q : U.Spot μ → V → Prop}
    (h : ∀ x, U.Tame μ (f x)) (a : ∀ w, ∃ R, Radial f w R ∧ q w R) :
    ∃ R, Calm R ∧ U.Rates μ f R ∧ ∀ w, q w (w.eval R) := by
  choose d hd hq using a
  obtain ⟨r,g,e⟩ := UFrame.exists_rates h (fun w => (hd w).concave) d (fun w => (hd w).deriv)
  obtain ⟨R,hR,he⟩ := Calm.of_tame g.rates
  have eqn (w : U.Spot μ) : w.eval R = w.eval r :=
    w.eval_eq ((g.rates.tendsto w).congr' (w.of_ae (P:=fun z => r z.1 z.2 = R z.1 z.2) he))
  exact ⟨_,hR,rates_replace g hR eqn,fun w => by rw [eqn,e]; exact hq w⟩

lemma spot_hits (w : U.Spot μ) : Hits U μ w.u Sigma.fst Sigma.snd :=
  tendsto_id.mono_right w.le_tail

end

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  {n : ℕ} {B : Movie K n 1} {T : Type} {H : Hall B T} {W : Wave B} [Fintype T] [NeZero n]
  {r : Roll K} {R : Theater B.C r} {E : Env H W R}

variable {Ω : W.I → Type} [∀ i, MeasurableSpace (Ω i)]
  {μ : ∀ i, Measure (Ω i)}

namespace Env

open Probability.Langlands

def opening (E : Env H W R) (y : Payloads W R)
    (e : ∀ i, Eye (W.engine R i).X (Ω i))
    (t : ∀ i, Ω i → Tone (Tape B T (W.k i))) (x i z) :=
  E.read y i (e i) z (t i z) x

variable (h : E.Sound) (y : Payloads W R)
  {e : ∀ i, Eye (W.engine R i).X (Ω i)}
  {t : ∀ i, Ω i → Tone (Tape B T (W.k i))}

lemma line_point (x : Return n T) (s t b : ℝ) :
    line (E.point (s • x)) (E.point (t • x)) b =
      E.point (((1-b)*s + b*t) • x) := by
  have ex (a : ℝ) : Cov.exp (-(a • x)) = Cov.pow (Cov.exp (-x)) a := by simp [Cov.pow]
  rw [point,point,point,ex,ex,ex,line_smul,line_pow,show s + (t-s)*b = (1-b)*s + b*t by ring]

lemma radial_reading {w : W.U.Spot μ} {d : Return n T}
    {f : Point (ReelIx n T) → ℝ}
    (g : ∀ x, w.eval (E.opening y e t x) = f (E.point x) - f (E.point 0))
    (c : ∀ p q s, s ∈ Set.Icc (0:ℝ) 1 → (1-s)*f p + s*f q ≤ f (line p q s))
    (a : HasGradientAt (fun x => f (E.point x)) d 0) :
    Radial (E.opening y e t) w d := by
  constructor <;> simp_rw [g]
  · intro x
    refine (ConcaveOn.sub ?_ (convexOn_const (f _) convex_univ))
    refine ⟨convex_univ, fun {s} _ {t} _ {a b} ha hb hab => ?_⟩
    rw [show a = 1-b by linarith]
    simp only [smul_eq_mul, ← line_point]
    exact c _ _ _ ⟨hb,by linarith⟩
  · intro x
    have l : HasDerivAt (fun s : ℝ => s • x) x 0 := by
      simpa using (hasDerivAt_id' (0:ℝ)).smul_const x
    rw [← zero_smul ℝ x] at a
    exact (a.hasFDerivAt.comp_hasDerivAt 0 l).sub_const _

include h

lemma screen_metric (x z) :
    Tendsto (fun i => dist ((E.screen y i).pt x) ((E.screen y i).pt z))
      W.U.f (𝓝 (dist (E.point x) (E.point z))) := by
  simpa [Env.screen,center] using
    h.calibrated.weighs.metric H.panel.stack (E.point x) (E.point z)

lemma opening_tame (b : ∀ i, (e i).Basic (μ i))
    (ht : Soft t) (rt : ∀ i z, Requests (t i z)) (x) :
    W.U.Tame μ (E.opening y e t x) := by
  obtain ⟨c,hc⟩ := ht.bound
  set d := dist (E.point x) (E.point 0)
  let m := (d+1) * (c * √(tapeMass n T))
  refine ⟨⟨Set.Icc (-m) m,isCompact_Icc,?_⟩,.of_forall fun i =>
    (((b i).meas _ _ (ht.meas i).aemeasurable).sub
      ((b i).meas _ _ (ht.meas i).aemeasurable)).aestronglyMeasurable⟩
  filter_upwards [h.speed,(screen_metric h y x 0).eventually (gt_mem_nhds (lt_add_one d))]
    with i hi hx
  filter_upwards [(b i).lip ((E.screen y i).pt x) ((E.screen y i).pt 0)] with z g
  refine abs_le.mp ((g _ (rt i z).good).trans (mul_le_mul hx.le ?_ dist_nonneg
    (dist_nonneg.trans hx.le)))
  rw [← hi.tape]
  exact Tone.dist_state_zero_le _ (hc i z)

lemma requests_fit (w : W.U.Spot μ)
    (ht : Soft t) (rt : ∀ i z, Requests (t i z)) :
    ∃ d, Fits w.f (fun z => (W.engine R z.1).X) (fun _ => Port.right)
      (fun z => t z.1 z.2) d := by
  obtain ⟨c,hc⟩ := ht.bound
  refine ⟨c,⟨.of_forall fun _ => (rt ..).good,⟨c,.of_forall fun _ => hc _ _⟩,
      c * √(tapeMass n T),?_⟩,fun _ ha => .of_forall fun z =>
    ⟨fun x y => ⟨(rt ..).pos x y,(le_abs_self _).trans ((hc _ _ x y).trans ha.le)⟩,
      (rt ..).shift⟩⟩
  filter_upwards [w.fst.eventually h.speed] with z hz
  rw [← hz.tape]
  exact Tone.dist_state_zero_le _ (hc _ _)

lemma radial_monitor [Hearing] [Compression]
    {w : W.U.Spot μ}
    {L : LegList B.C (fun z : Sigma Ω => W.k z.1)}
    (hc : Hears (pattern B) w.u (fun z => W.k z.1) 1 (fun z => W.pick z.1)
      (fun z => E.loom z.1) (fun z => e z.1) Sigma.snd L)
    (ht : Soft t) (rt : ∀ i z, Requests (t i z)) :
    ∃ d, Radial (E.opening y e t) w d ∧
      Monitor H.panel ((pattern B).circuit w.u _ (fun z => W.pick z.1) L)
        (fun z => t z.1 z.2) d := by
  obtain ⟨c,fit⟩ := requests_fit h w ht rt
  have re := hc.reaction_right H.panel.stack (fun z => y z.1) fit
  refine ⟨_,radial_reading y ?_ re.concave (re.gradient E.frame),
    re.nonneg E.frame, ?_, ?_⟩
  · intro x
    apply w.eval_eq
    simp_rw [opening, read, Env.screen, screen_pt]
    have a := ((hc.exposure H.panel.stack).right (fun z => y z.1)).tendsto_sub
      fit.toModerate (E.point 0) (E.point x)
    rw [one_mul] at a
    exact a
  · rintro _ _ _ _ _ _ ⟨_,j,rfl⟩ g
    rw [← h.F]
    exact re.lower j g E.frame
  · rintro _ _ _ _ _ _ ⟨_,j,rfl⟩ g
    rw [← h.G, Matrix.coe_units_inv, cut, conjTranspose_conjTranspose]
    exact re.upper j g E.frame

end Env

abbrev Wave.Pod (W : Wave B) (a : Patch) := W.U.Spot (W.μ a)

def Guard (H : Hall B T) {a : Patch} (w : W.Pod a) (r : Return n T) : Prop :=
  (r = 0 ∧ ∀ᶠ z in w.f, z.2 ∉ H.zone a) ∨
  ∃ C : Link B w.f (fun z => W.k z.1),
    Monitor H.panel C (fun z => H.sound a z.2) r

namespace Env.Sound

variable [Hearing] [Compression] (h : E.Sound) (y : Payloads W R)
include h

lemma till {S : Shadow H W} (hs : S.Valid) {p} (hp : p ∈ H.primes) :
    (E.till y p).Valid S := by
  have pg := h.hall.good hp
  refine ⟨⟨fun _ _ => hs.tight.calm_gather _,?_⟩,h.speed.mono fun _ hi => hi.speaker,?_⟩
  · intro r hr
    refine rates_congr rates_zero (.of_forall fun i x z => ?_)
    change E.read y i ((W.engine R i).ray p r) z 0 x = 0
    simp [read, ((h.core i).ray pg hr).zero_right]
  · intro r hr t ht rt
    exact answer
      (opening_tame h y (fun i => (h.core i).ray pg hr) ht rt)
      (fun w => radial_monitor h y (h.calibrated.hears_ray h.fine pg hr (spot_hits w)) ht rt)

lemma proto (a : Patch) :
    ∃ R, Calm R ∧ W.U.Rates (W.μ a) (E.readAt y a) R ∧
      ∀ w : W.Pod a, Guard H w (w.eval R) := by
  have ht := h.hall.soft W a
  have rt (i : W.I) := h.hall.requests a (k:=W.k i)
  have tame : ∀ x, W.U.Tame (W.μ a) (E.readAt y a x) :=
    opening_tame h y (fun i => h.basic i a) ht rt
  refine answer tame fun w => ?_
  by_cases hw : ∀ᶠ z in w.f, z.2 ∈ H.zone a
  · have ha : a ∈ H.patches := hw.exists.choose_spec.1
    have : ∃ L, Hears (pattern B) w.u (fun z => W.k z.1) 1 (fun z => W.pick z.1)
        (fun z => E.loom z.1) (fun z => W.eye R z.1 a) Sigma.snd L := by
      cases a with
      | rel => exact ⟨_,h.calibrated.hears_rel h.fine (spot_hits w)
          ⟨H.span,hw.mono fun _ h => h.2⟩⟩
      | axis b p => exact ⟨_,h.calibrated.hears_axis h.fine b
          (h.hall.good (H.axis_mem.mp ha)) (spot_hits w)⟩
    obtain ⟨_,hc⟩ := this
    obtain ⟨d,g,v⟩ := radial_monitor h y (w:=w) (e:=fun i => W.eye R i a) hc ht rt
    exact ⟨_,g,.inr ⟨_,v⟩⟩
  · have off : ∀ᶠ z in w.f, z.2 ∉ H.zone a := w.1.compl_mem_iff_notMem.mpr hw
    exact ⟨0,radial_zero _ fun _ => w.eval_eq (tendsto_const_nhds.congr'
      (off.mono fun _ hz => (h.read_off _ _ _ _ _ hz).symm)), .inl ⟨rfl,off⟩⟩

end Env.Sound

end OAI.NumberTheory.Langlands.BlochKato.SW
