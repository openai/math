module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Template.Ribbon
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Template.Nudge
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Oscillator.Gauss
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Oscillator.Defined

/-!
# Stamp transmission

Build tapes for walks from voltage and approximate parameter ribbons,
given offers with frame pads.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Template

open OC Filter _root_.OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed _root_.OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Literal Oscillator
open scoped Ac

variable {p : ℕ} [Fact p.Prime] {s : Scale} {C : Ac.{0}} [Tensor C]
  {good : C → Prop} {N : Type} {q : Scene C (RayStar N) good}
  {I : Incarnation s C (QpBar p)}
  {f : Frame s} {r : Reader s (QpBar p) N q.data} {R : Reserve f r}

open ArithmeticIntersections.Literal (Sheet SheetDom stageImage SheetTheory)
open scoped Topology

variable {S : Reel.StudyOf p} {A : S.Star} {l : Lot A}

lemma cp_near {x : Cp p} {δ : ℝ} (h : 0 < δ) :
    ∃ u : QpBar p, dist (algebraMap _ _ u) x ≤ δ := by
  obtain ⟨u, k⟩ := (Cp.denseRange p).exists_dist_lt x h
  exact ⟨u, by rw [dist_comm]; exact k.le⟩

lemma cp_two {x y z : Cp p} {δ : ℝ} (h : dist x y ≤ δ) (g : dist y z ≤ δ) :
    dist x z ≤ δ :=
  (IsUltrametricDist.dist_triangle_max _ _ _).trans (max_le h g)

lemma cp_flip {x y : Cp p} {δ : ℝ} (h : dist x y ≤ δ) : dist y x ≤ δ :=
  (dist_comm y x).le.trans h

structure RelaySample {w : Walk l s} (g : SheetDom A → Cp p) (u : QpBar p) (δ η : ℝ)
    (b : w.c.J → QpBar p) (r : Ribbon w) (d : ℕ) : Prop extends r.Sample g d δ where
  remote (j) : dist (algebraMap _ _ (b j)) (g (w.anchor j)) ≤ δ
  center (i k) : r i k none = u
  tiny (i k j m) : dist (r i k (some (j, m))) (b j) ≤ η

lemma relay_sample (s : Scale) {g} (hg : Analytic l g) {δ η : ℝ}
    (hd : 0 < δ) (he : 0 < η)
    {u : QpBar p} (hu : dist (algebraMap _ _ u) (g l.atPt) ≤ δ) :
    ∃ d, ∀ᶠ w in tight l s, ∃ b, ∃ r : Ribbon w, RelaySample g u δ η b r d := by
  let c := algebraMap _ (Cp p) u - g l.atPt
  have shift x : dist (g x + c) (g x) ≤ δ := by
    rw [dist_eq_norm, add_sub_cancel_left]
    rwa [dist_eq_norm] at hu
  obtain ⟨d, hh⟩ := hg.sample s (lt_min hd he)
  use d
  filter_upwards [hh] with w k
  obtain ⟨r, m⟩ := k
  choose b hb using fun j => cp_near (x := g (w.anchor j) + c) (lt_min hd he)
  let a : Ribbon w := fun i k t => r i k t + (u - r i k none)
  have near i k t : dist (algebraMap _ _ (a i k t)) (g (w.ref t) + c) ≤ min δ η := by
    simp only [a, c, map_add, map_sub]
    apply cp_two (y := g (w.ref t) + (algebraMap _ _ u - algebraMap _ _ (r i k none)))
    · rw [dist_add_right]
      exact m.close ..
    rw [dist_add_left, dist_sub_left]
    exact m.close i k none
  refine ⟨b, a, ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩⟩
  · exact fun i k => add_mem (m.band i k) ((w.c.grid k).const ..)
  · filter_upwards [m.fixed, stages_eventually_mem p u] with E z zu i k t
    exact E.add_mem (z ..) (E.sub_mem zu (z ..))
  · exact fun i k t => cp_two (le_min_iff.mp (near i k t)).1 (shift _)
  · exact fun j => cp_two (le_min_iff.mp (hb j)).1 (shift _)
  · intro i k; simp [a]
  · intro i k j t
    rw [dist_eq_norm, ← norm_algebraMap' (Cp p), map_sub, ← dist_eq_norm]
    exact (le_min_iff.mp (cp_two (near ..) (cp_flip (hb j)))).2

variable {H L : Type} [Finite H]

structure Envelope {w : Walk l s} {c : Cap s p N L} (P : c.Program H)
    (u : H → QpBar p) (v : w.c.J → H → QpBar p) (d : ℕ)
    (a : H → Ribbon w) : Prop where
  band (x i k) : a x i k ∈ (w.c.grid k).band d
  fixed (x) : (a x).Fixed
  center (x i k) : a x i k none = u x
  nudge (i k j m) {Q g} : Gauss c.weight Q g →
    Gauss c.weight (c.nudge P (v j) (fun x => a x i k (some (j, m))) Q) g

def Parametric (g : H → SheetDom A → Cp p) (δ : ℝ) (z : SheetDom A)
    (u : H → QpBar p) : Prop :=
  ∀ x, dist (algebraMap _ _ (u x)) (g x z) ≤ δ

lemma envelope {g : H → SheetDom A → Cp p} (hg : ∀ x, Analytic l (g x))
    {δ : ℝ} (hd : 0 < δ) {u} (hu : Parametric g δ l.atPt u)
    {c : Cap s p N L} (P : c.Program H) :
    ∃ d, ∀ᶠ w in tight l s, ∃ v : w.c.J → H → QpBar p,
      (∀ j, Parametric g δ (w.anchor j) (v j)) ∧ ∃ a, Envelope P u v d a := by
  choose M hM using fun x => l.L.arena.bdd (hg x).reg
  obtain ⟨B, hB⟩ := (Set.finite_range M).bddAbove
  have norm (x z) (t : QpBar p) (ht : dist (algebraMap _ _ t) (g x z) ≤ δ) :
      ‖t‖ ≤ δ + B := by
    rw [← norm_algebraMap' (Cp p), ← dist_zero_right]
    exact (dist_triangle _ _ _).trans (add_le_add ht
      (by rw [dist_zero_right]; exact (hM ..).trans (hB (Set.mem_range_self x))))
  obtain ⟨η, he, hm⟩ := c.nudge_gauss P (δ + B)
  choose d sample using fun x => relay_sample s (hg x) hd he (hu x)
  obtain ⟨D, hD⟩ := (Set.finite_range d).bddAbove
  use D
  filter_upwards [eventually_all.mpr sample] with w k
  choose b a k using k
  refine ⟨fun j x => b x j, fun j x => (k x).remote j, a,
    ⟨fun x i t => (w.c.grid t).mono (hD (Set.mem_range_self x)) ((k x).band i t),
      fun x => (k x).fixed, fun x => (k x).center, ?_⟩⟩
  intro i t j m
  exact hm _ _ (fun x => norm _ _ _ ((k x).remote j))
    (fun x => norm _ _ _ ((k x).close ..)) (fun x => (k x).tiny ..)

namespace Round

/-- Quoted terms from the anchors. -/
structure Quotes {a : Round I R} (w : Walk l s) (P : a.cap.Program H)
    (v : w.c.J → H → QpBar p) (τ : a.T → SheetDom A → ℝ)
    (o : w.c.J → a.Offer) : Prop where
  valid (j) : (o j).Valid
  signal (j) : (o j).z = a.cap.run P (v j)
  score (t j) : τ t (w.anchor j) = (o j).score t - (o j).rate

def Bids {a : Round I R} (w : Walk l s) (P : a.cap.Program H)
    (τ : a.T → SheetDom A → ℝ) (d : ℕ) (v : w.c.J → H → QpBar p) : Prop :=
  ∃ o, Quotes w P v τ o ∧ ∀ t, ∃ π : Pads w.c a.Y.wire.space,
    π.Work d (a.stock t) (fun j => (o j).stock t)

lemma stamps {a : Round I R} (ha : a.Licensed)
    {P : a.cap.Program H} {u : H → QpBar p} (center : a.z = a.cap.run P u)
    {g : H → SheetDom A → Cp p} (hg : ∀ x, Analytic l (g x))
    {δ : ℝ} (hd : 0 < δ) (hu : Parametric g δ l.atPt u)
    {τ : a.T → SheetDom A → ℝ} (ht : ∀ t, Tension l f (τ t))
    {B : ℝ} (score : ∀ t, τ t l.atPt = a.score t - B)
    {d : ℕ}
    (bids : ∀ᶠ w in tight l s, ∀ v, (∀ j, Parametric g δ (w.anchor j) (v j)) →
      Bids (a := a) w P τ d v)
    {ε : ℝ} (he : 0 < ε) :
    a.Streams (B + ε + ε) := by
  choose n volt using fun t => ht t ε he
  obtain ⟨N', upper⟩ := (Set.finite_range n).bddAbove
  obtain ⟨e, env⟩ := envelope hg hd hu P
  obtain ⟨m, deg⟩ := ha.legal.tame.degree
  let D := max d (N' + e * a.cap.size P * m)
  have mem j i y x : a.g.val j i y x ∈ a.g.all i := ⟨_, _, _, rfl⟩
  suffices ∀ᶠ w in tight l s, ∃ t : a.Tape w.c, t.Works D (B + ε + ε) by
    obtain ⟨ρ, positive, k⟩ := this
    exact streams l _ D positive k
  filter_upwards [eventually_all.mpr volt, env, bids] with w gauge near issue
  obtain ⟨v, remote, b, kb⟩ := near
  obtain ⟨o, quoteOk, pads⟩ := issue v remote
  choose π kπ using pads
  choose r voltage using gauge
  let value i k t : H → QpBar p := fun x => b x i k t
  let tape : a.Tape w.c :=
    ⟨o, π, fun i k j h z t => Matrix.of fun y x =>
      r t i k (some (j, h)) •
        a.cap.nudge P (v j) (value i k (some (j, h))) (a.g.val z i y x)⟩
  refine ⟨tape, ⟨quoteOk.valid, fun t => (kπ t).mono (le_max_left ..), ?_, ?_, ?_, ?_⟩⟩
  · filter_upwards [ha.legal.tame.defined,
      eventually_all.mpr fun y => eventually_defined (P y),
      eventually_all.mpr kb.fixed, eventually_all.mpr fun t => (voltage t).fixed,
      eventually_all.mpr fun j => eventually_all.mpr fun x => stages_eventually_mem p (v j x)]
      with E k program param scalar node
    filter_upwards [k] with i k t j h z tag y x
    simp only [tape, Matrix.of_apply, Algebra.smul_def, MvPolynomial.algebraMap_eq]
    exact (defined_C (scalar ..)).mul
      (a.cap.nudge_defined P program (node j) (fun _ => param ..) (k _ (mem ..)))
  · use a.cap.size P * m
    filter_upwards [deg] with i hi k j h z t y x
    simp only [tape, Matrix.of_apply, Algebra.smul_def, MvPolynomial.algebraMap_eq]
    apply (MvPolynomial.totalDegree_mul ..).trans
    rw [MvPolynomial.totalDegree_C, zero_add, mul_assoc]
    exact (a.cap.nudge_degree ..).trans (Nat.mul_le_mul_left _ (hi _ (mem ..)))
  · filter_upwards [ha.legal.cost ε he, eventually_all.mpr fun t => (voltage t).cost]
      with i cost c k j h z t y x
    simp only [Tape.goal, Offer.delta, tape, Matrix.of_apply, Algebra.smul_def,
      MvPolynomial.algebraMap_eq]
    refine Gauss.mono ((gauss_C (c t k (some (j, h)))).mul (kb.nudge i k j h (cost z y x))) ?_
    simp only [Walk.ref, paint, score, quoteOk.score]
    exact le_of_eq (by ring)
  · filter_upwards [deg] with i hi k z t y x
    have eq : tape.track i k z t y x =
        fun c => r t i k c • a.cap.plug (a.cap.run P (value i k c)) (a.g.val z i y x) := by
      funext c
      rcases c with _ | ⟨j, h⟩
      · rw [Tape.track, paint, center, (voltage t).center, one_smul,
          show value i k none = u from funext fun x => kb.center ..]
      simp only [Tape.track, paint, tape, Matrix.of_apply, quoteOk.signal, map_smul, Cap.plug_nudge]
    rw [eq]
    refine (Grid.Band.smul ((voltage t).band i k)
      (a.cap.plug_band P (v := value i k) (fun x => kb.band ..) _)).mono ?_
    apply le_trans _ (Nat.mul_le_mul_right _ (le_max_right ..))
    rw [add_mul, mul_assoc _ m]
    exact Nat.add_le_add (Nat.mul_le_mul_right _ (upper (Set.mem_range_self t)))
      (Nat.mul_le_mul_left _ (hi _ (mem ..)))

end Round

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Template
