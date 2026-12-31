module

public import OAI.NumberTheory.Langlands.BlochKato.ReplicaAPI
public import OAI.NumberTheory.Langlands.BlochKato.FlipAPI
public import OAI.Probability.Langlands.PointLift
import OAI.NumberTheory.Langlands.BlochKato.Eye.CaptureSolar
import OAI.NumberTheory.Langlands.BlochKato.CATChart.CATCone

/-!
# Pointwise lift of the replica distances

Set the replica's solar distances by pointwise lifting the weak-*
limits of the squares, followed by taking the square root. Linear
inequalities transfer exactly. In particular each label's array
is CAT(0)-realizable by the finite-test criterion, even indexing
by all representative sequences of replica points. Consequently,
independence of representatives follows from the distance upper bound.
-/

namespace OAI.NumberTheory.Langlands.BlochKato.Eye

open Analysis.Langlands Probability.Langlands

noncomputable section

open MeasureTheory Filter EN Lab
open scoped Topology

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} (L : PointLift μ)

structure Dug (F : ℕ → Ω → ℝ) (f : Ω → ℝ) : Prop where
  capture : Capture μ F f
  tendsto (ω) : Tendsto f (L ω) (𝓝 (f ω))

variable [SigmaFinite μ] {F G : ℕ → Ω → ℝ} {f g : Ω → ℝ}

def dig (F : ℕ → Ω → ℝ) (ω : Ω) := limUnder (L ω) (capture μ F)

lemma ae_dig (F) : capture μ F =ᵐ[μ] dig L F :=
  (L.ae_tendsto (WeakMean.measurable _ _ _).aemeasurable).mono
    (fun _ h => h.limUnder_eq.symm)

lemma dug (h : InBounds μ F) : Dug L F (dig L F) := by
  refine ⟨(Capture.of_bounds h).congr (ae_dig L _), fun ω => ?_⟩
  obtain ⟨C, h⟩ := h
  have hc : Set.Icc (-C) C ∈ (L ω).map (capture μ F) :=
    L.le_ae ω ((WeakMean.abs_le _ h).mono fun _ => abs_le.mp)
  obtain ⟨x, -, hx⟩ := isCompact_Icc.ultrafilter_le_nhds' _ hc
  change Tendsto _ _ (𝓝 x) at hx
  rw [dig, hx.limUnder_eq]
  exact hx.congr' ((ae_dig L _).filter_mono (L.le_ae ω))

namespace Dug

variable {L}

lemma le (hf : Dug L F f) (hg : Dug L G g) (h : ∀ n ω, F n ω ≤ G n ω) (ω) :
    f ω ≤ g ω :=
  le_of_tendsto_of_tendsto (hf.tendsto ω) (hg.tendsto ω)
    (L.le_ae ω (hf.capture.mono hg.capture (.of_forall fun n => .of_forall (h n))))

lemma eq (hf : Dug L F f) (hg : Dug L G g) (h : ∀ n ω, F n ω = G n ω) (ω) :
    f ω = g ω :=
  le_antisymm (hf.le hg (fun n ω => (h n ω).le) ω) (hg.le hf (fun n ω => (h n ω).ge) ω)

omit [SigmaFinite μ]

lemma limit {c : ℕ → ℝ} {a : ℝ} (hc : Tendsto c UFrame.omega.f (𝓝 a)) :
    Dug L (fun n _ => c n) (fun _ => a) :=
  ⟨.limit hc, fun _ => tendsto_const_nhds⟩

lemma add (hf : Dug L F f) (hg : Dug L G g) :
    Dug L (fun n ω => F n ω + G n ω) (fun ω => f ω + g ω) :=
  ⟨hf.capture.add hg.capture, fun ω => (hf.tendsto ω).add (hg.tendsto ω)⟩

lemma const_mul (hf : Dug L F f) (c : ℝ) :
    Dug L (fun n ω => c * F n ω) (fun ω => c * f ω) :=
  ⟨hf.capture.const_mul c, fun ω => (hf.tendsto ω).const_mul c⟩

lemma sum {ι} {F : ι → ℕ → Ω → ℝ} {f : ι → Ω → ℝ}
    (h : ∀ i, Dug L (F i) (f i)) (s : Finset ι) :
    Dug L (fun n ω => ∑ i ∈ s, F i n ω) (fun ω => ∑ i ∈ s, f i ω) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact limit tendsto_const_nhds
  | insert _ _ hi ih => simp only [Finset.sum_insert hi]; exact (h _).add ih

end Dug

variable {X : Geo finiteKit} {A : Lab finiteKit}
  (e : Eye X Ω) (d : PosReal)

def liftShade (ω : Ω) : Shade (replica d X) where
  D x y := Real.sqrt (dig L (e.solar d (repRealizer x) (repRealizer y)) ω)

variable [ReplicaAPI] {e} {d} {u v : RepSeq X A} {x y : State (replica d X) A}

variable (he : e.Law μ)
include he

lemma dugSolar (hu : RepTo u x) (hv : RepTo v y) :
    Dug L (e.solar d u v) (dig L (e.solar d u v)) :=
  dug L (he.solar_bounds hu hv)

open CATChart

lemma array {ι : Type} [Nonempty ι] (u : ι → RepSeq X A)
    (h : ∀ i, ∃ x : State (replica d X) A, RepTo (u i) x) (ω : Ω) :
    Realizes (fun ij => dig L (e.solar d (u ij.1) (u ij.2)) ω) := by
  refine by_tests fun s c hc => ?_
  choose x hx using h
  apply (Dug.sum (fun i => (dugSolar L he (hx _) (hx _)).const_mul (c i)) s).le
    (.limit tendsto_const_nhds) _ ω
  intro n t
  apply hc
  have h : Realizes (fun ij : ι × ι => (e.shade t).D (u ij.1 n) (u ij.2 n) ^ 2) := by
    obtain ⟨W⟩ := (he.law t).exists_image (rep n A)
    exact ⟨⟨W.Space, fun i => W.pt (u i n), fun i j => by rw [W.dist_pt]⟩⟩
  exact h.scale (sq_nonneg _)

lemma digs_le (hu : RepTo u x) (hv : RepTo v y) (ω) :
    dig L (e.solar d u v) ω ≤ dist x y ^ 2 :=
  (dugSolar L he hu hv).le (.limit ((hu.dist hv).pow 2)) (he.solar_le d u v) ω

lemma liftSq (hu : RepTo u x) (hv : RepTo v y) (ω) :
    (liftShade L e d ω).D x y ^ 2 = dig L (e.solar d u v) ω := by
  let ι := {u : RepSeq X A // ∃ x : State (replica d X) A, RepTo u x}
  let i (x : State (replica d X) A) : ι := ⟨_, x, repTo_realizer x⟩
  have : Nonempty ι := ⟨i x⟩
  obtain ⟨W⟩ := array L he Subtype.val (fun i : ι => i.property) ω
  have eq (j : ι) (x) (h : RepTo j.val x) : W.pt (i x) = W.pt j := by
    have e : dist (W.pt (i x)) (W.pt j) ^ 2 ≤ dist x x ^ 2 := by
      rw [W.dist_pt]
      exact digs_le L he (repTo_realizer x) h ω
    rw [sq_le_sq₀ dist_nonneg dist_nonneg, dist_self] at e
    exact dist_le_zero.mp e
  let j : ι := ⟨u, x, hu⟩
  let k : ι := ⟨v, y, hv⟩
  have dist (i j : ι) :
      dist (W.pt i) (W.pt j) ^ 2 = dig L (e.solar d i.val j.val) ω := W.dist_pt ..
  change Real.sqrt (dig L (e.solar d (i x).val (i y).val) ω)^2 = _
  rw [← dist, Real.sqrt_sq dist_nonneg, eq j x hu, eq k y hv]
  exact dist j k

lemma liftDug (hu : RepTo u x) (hv : RepTo v y) :
    Dug L (e.solar d u v) (fun ω => (liftShade L e d ω).D x y ^ 2) := by
  simp only [liftSq L he hu hv]
  exact dugSolar L he hu hv

variable (d)

omit he [ReplicaAPI] in
lemma liftNonneg (ω) (x y : State (replica d X) A) :
    0 ≤ (liftShade L e d ω).D x y :=
  Real.sqrt_nonneg _

lemma liftExact (ω) {u v : RepSeq X A} {x y : State (replica d X) A}
    (hu : RepTo u x) (hv : RepTo v y)
    (h : ∀ n ω, (e.shade ω).D (u n) (v n) = dist (u n) (v n)) :
    (liftShade L e d ω).D x y = dist x y :=
  (sq_eq_sq₀ (liftNonneg ..) dist_nonneg).mp
    ((liftDug L he hu hv).eq (.limit ((hu.dist hv).pow 2))
      (fun n t => by rw [solar, h, mul_pow]) ω)

lemma liftLaw (ω) : (liftShade L e d ω).Law where
  exists_image A := by
    let I := State (replica d X) A
    have : Nonempty I := ⟨0⟩
    obtain ⟨W⟩ := array L he repRealizer (fun i : I => ⟨i, repTo_realizer i⟩) ω
    refine ⟨⟨W.X, W.pt, fun x y => (sq_eq_sq₀ dist_nonneg (liftNonneg ..)).mp ?_⟩⟩
    rw [W.dist_pt, liftSq L he (repTo_realizer x) (repTo_realizer y)]
  le x y := by
    rw [← sq_le_sq₀ (liftNonneg ..) dist_nonneg,
      liftSq L he (repTo_realizer x) (repTo_realizer y)]
    exact digs_le L he (repTo_realizer x) (repTo_realizer y) ω

  norm x := liftExact L d he ω (repTo_realizer x) (repTo_zero ..)
    (fun _ t => (he.law t).norm _)
  gate g x y := by
    have hx := repTo_realizer x
    have hy := repTo_realizer y
    exact (sq_eq_sq₀ (liftNonneg ..) (liftNonneg ..)).mp
      ((liftDug L he (hx.push g) (hy.push g)).eq (liftDug L he hx hy)
        (fun n t => by rw [solar, solar, (he.law t).gate]) ω)
  pad B x y := by
    have hx := repTo_realizer x
    have hy := repTo_realizer y
    have h0 := repTo_zero d X B
    exact (sq_eq_sq₀ (liftNonneg ..) (liftNonneg ..)).mp
      ((liftDug L he (hx.tens h0) (hy.tens h0)).eq (liftDug L he hx hy)
        (fun n t => by rw [solar, solar, repTens, repTens, (he.law t).gate, (he.law t).pad]) ω)
  line A s t := liftExact L d he ω
    (repTo_anchor _ _ _ tendsto_const_nhds)
    (repTo_anchor _ _ _ tendsto_const_nhds)
    (fun _ t => (he.law t).line ..)

lemma liftTendsto (ω) (x y : State (replica d X) A) :
    Tendsto (fun t => (liftShade L e d t).D x y) (L ω)
      (𝓝 ((liftShade L e d ω).D x y)) := by
  simpa only [Real.sqrt_sq (liftNonneg ..)] using
    ((liftDug L he (repTo_realizer x) (repTo_realizer y)).tendsto ω).sqrt

lemma liftReplica [IsCone X] : e.IsReplica μ d (ofShade (liftShade L e d)) where
  law := .ofShade (liftLaw L d he) (fun _ _ _ =>
    ((WeakMean.measurable _ _ _).aemeasurable.congr (ae_dig L _)).sqrt)
  weakly hu hv := by
    rw [shade_ofShade]
    exact (liftDug L he hu hv).capture.weakly (he.solar_meas d _ _)
  eq_const x y a := by
    rw [shade_ofShade]
    exact fun h ω => tendsto_nhds_unique ((liftTendsto L d he ω x y).congr' (L.le_ae ω h))
      tendsto_const_nhds
  eq_of_ae x y z w := by
    rw [shade_ofShade]
    exact fun h ω => tendsto_nhds_unique ((liftTendsto L d he ω x y).congr' (L.le_ae ω h))
      (liftTendsto L d he ω z w)

end

public theorem liftAPI [ReplicaAPI] [FlipAPI] [PointLift.API.{0}] : RepEyeAPI where
  repLaw h d := repLaw_of_exists h ⟨_, liftReplica (Classical.choice (PointLift.nonempty _)) d h⟩

end OAI.NumberTheory.Langlands.BlochKato.Eye
