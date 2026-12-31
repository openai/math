module

public import OAI.NumberTheory.Langlands.BlochKato.Pump.Carousel.Exposure
public import OAI.NumberTheory.Langlands.BlochKato.Pump.Deck.Night
public import OAI.NumberTheory.Langlands.BlochKato.Kit.ViewsAPI
public import OAI.NumberTheory.Langlands.BlochKato.Pump.Fare
import OAI.NumberTheory.Langlands.PhaseNeZero
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym

/-!
# Assembling Pump power: stacked lenses

Ordinary and exceptional mean losses. Also release from rack fog.
-/

@[expose] public noncomputable section

open OAI.Analysis.Langlands

namespace OAI.NumberTheory.Langlands.BlochKato.Pump

open Section Section.Fam Mark Lab EN _root_.MeasureTheory _root_.Filter
open scoped _root_.Topology

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G] {B : Surface G}
  {F : Fam B.D} [Scene F] [Gates F] {A A' : Lab finiteKit}

class Stack : Prop where
  rack : RackAPI
  replica : ReplicaAPI
  grades : ReplicaGradesAPI
  eyes : RepEyeAPI
  views : Kit.ViewsAPI
  meas : Scope.MeasAPI
  blend : Radar.BlendAPI

attribute [scoped instance] Stack.rack Stack.replica Stack.grades Stack.eyes
  Stack.views Stack.meas Stack.blend

namespace Carousel

variable (R : Carousel F) {n : ℕ}

variable [Stack] [F.Sound] [SecondCountableTopology G] {s : Scale}
  {p : Nat.Primes} {r t : ℝ}

lemma release {f : Age G} (hf : 0 ≤ f) (hw : Surface.Short f) (i)
    {k} (hk : 0 < k) (ht : 0 < t)
    (deep : ∀ z, 0 < f z → 8*k*t ≤ f z)
    {x y : State (R.Y n) A} (hx : (R.T n).Fine x k) (hy : (R.T n).Fine y k)
    (hs : ∃ g : Gate A A, push g x = y ∧ push g y = x) :
    relay i f (blink R.E.rel t (R.insert n x) (R.insert n y)) ≤
      4 * B.D.deg (B.rel f) i * ((R.T n).fog i (B.rel f)).gap x y ^ 2 := by
  have h := (R.T n).dv
  have a := h.rel_arc hf hw i
  refine (R.print_release R.good.eyes.rel R.good.eyes.prism_rel ht hs
    (fun z => mul_nonneg (a.k_nn z) (hf z)) a.weight).trans ?_

  simp only [R.print_eq R.good.eyes.sees_rel ht, (R.T n).fog_gap _ _ (R.pin n A)]
  exact a.release hk hx hy ht deep

variable {x y : State R.Z A}

omit [SecondCountableTopology G] in
lemma glow {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    [MeasurableSpace.CountablyGenerated Ω] [SigmaFinite μ] [NeZero μ]
    {g : Ω → Gauge F} {e : Eye R.X Ω}
    (he : e.Law μ) (sees : R.K.Sees e (fun z => (g z).scope))
    {i : Bool} {d : B.D} {k f : Ω → ℝ}
    (arc : ∀ n, (R.deck n).Arc g μ k i d f)
    (hx : Tiny R.E s x) (hy : Tiny R.E s y) (ht : 0 < t)
    (small : ∀ z, f z ≤ s 1 * t)
    (big : s (-1) ≤ B.D.deg d i) :
    (∫ z, k z * f z * (dist x y^2 - blink (e.repl μ R.d) t x y z) ∂μ) ≤
      s (-1) * B.D.deg d i := by
  have a := arc 0
  rw [mul_comm]
  refine (average he ht a.weight (fun z => mul_nonneg (a.k_nn z) (a.f_nn z))
    a.total.le hx hy ?_).trans (mul_le_mul_of_nonneg_left (s.mono) a.nonneg)
  intro n _ x _ y lx ly
  simp only [R.print_eq sees ht, ← R.plot_dist x y]
  exact (arc n).loss lx.fit ly.fit
    (by rw [R.plot_dist]; exact lx.dist1 ly) ht small big

lemma glow_rel (hx : Tiny R.E s x) (hy : Tiny R.E s y) {f : Age G}
    (hf : 0 ≤ f) (hw : Surface.Short f)
    (ht : 0 < t) (small : ∀ z, f z ≤ t) {i}
    (big : s (-1) ≤ B.D.deg (B.rel f) i) :
    relay i f (fun z => dist x y ^ 2 - blink R.E.rel t x y z)
      ≤ s (-1) * B.D.deg (B.rel f) i :=
  R.glow R.good.eyes.rel R.good.eyes.sees_rel (fun n => (R.T n).dv.rel_arc hf hw i)
    hx hy ht (fun z => (small z).trans (le_mul_of_one_le_left ht.le
      (by linarith only [s.hundred]))) big

lemma glow_axis (hx : Tiny R.E s x) (hy : Tiny R.E s y)
    (hp : p ∈ B.good) (i) (ht : s (-1) ≤ t) :
    (∫ z, dist x y ^ 2 - blink (R.E.axis i p) t x y z ∂phaseMeasure G p)
      ≤ s (-1) * logPrime p := by
  have e : 1 ≤ s 1 * t := (show s 1 * s (-1) = 1 by rw [s.mul]; exact s.zero).symm.le.trans
    (mul_le_mul_of_nonneg_left ht (s.nn _))
  have l : s (-1) ≤ logPrime p := by
    refine le_trans ?_ (log_two_le_logPrime p)
    have m : 2 * s (-1) ≤ 1 := (s.two.mul (s.cap _)).le.trans_eq s.zero
    linarith only [Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ)<2), m]
  have cost : B.D.deg (Deck.stripe B i p) i = logPrime p := by simp [Deck.stripe_deg]
  have g := R.glow (R.good.eyes.axis i p) (R.good.eyes.sees_axis i hp)
    (fun n => (R.T n).dv.axis_arc hp i) hx hy ((s.pos _).trans_le ht) (fun _ => e)
    (by rw [cost]; exact l)
  simp only [one_mul, cost] at g
  exact g

lemma glow_ray (h : FarRay B s p r t) (hx : Tiny R.E s x) (hy : Tiny R.E s y) :
    (∫ z, dist x y ^ 2 - blink (R.E.ray p r) t x y z ∂legMeasure G p) ≤ s (-1) := by
  have law := R.good.eyes.ray h.good h.rpos
  rw [← one_mul (∫ z, _ ∂legMeasure G p), ← integral_const_mul]
  refine (average law h.tpos (integrable_const 1) (fun _ => zero_le_one)
    (by simpa using h.mass.le) hx hy ?_ (M := s 2)).trans (((s.cap _).mul (s.cap _)).atMost _)
  intro n _ a _ b ha hb
  simp only [one_mul]
  have bgt := (R.T n).dv.night h ha.torch hb.torch
    (by rw [R.bright_dist]; exact ha.dist1 hb)
  have pr z := R.bright_print (R.good.eyes.sees_ray h.good h.rpos) h.tpos a b
    ((R.T n).dv.ray_valid h.good h.rpos z) s
  simp only [R.bright_dist] at bgt
  rw [s.mul]
  refine Budget.integral_le ((bgt.widen _).below (Eventually.of_forall (fun z =>
    le_of_eq (congrArg (fun v => dist a b ^ 2 - v) (pr z).symm)))) ?_
  refine (integrable_const _).sub ?_
  simpa only [one_mul] using R.print_int law h.tpos a b (integrable_const 1)

/-- Stage version of forward comparison; on the unshifted near-prints,
with common spike error. -/
lemma glow_up (h : FarRay B s p r t) {u} (hu : 0 < u) (l : ℤ)
    {a b x y : State (R.Y n) A}
    (lx : R.Lit s a x) (ly : R.Lit s b y) :
    ∃ e, 0 ≤ e ∧ Integrable e (legMeasure G p) ∧
      (∫ z, e z ∂legMeasure G p) ≤ s (-1) ∧
      ∀ g : Gate A A, ∀ᵐ z ∂legMeasure G p,
        2*t ≤ u * Surface.rayFactor r (phaseLeg (B.phi p) l z) →
        R.printSq (R.K.ray p r) t a (push g b) z ≤
          2 * R.printSq R.K.rel u a (push g b) (phaseLeg (B.phi p) l z) + e z := by
  have dv := (R.T n).dv
  obtain ⟨e, ne, ie, ce, be⟩ := (((dv.off_cost h lx.torch ly.torch).plus
    (h.const ((s.const 3).mul (s.cap (-30))))).widen (-1))
  refine ⟨e, ne, ie, ce, fun g => ?_⟩
  have lg := ly.push g
  obtain ⟨c, eg⟩ := R.bright_push s y g
  filter_upwards [dv.forward h lx.torch lg.torch hu l, be] with z hz bz
  intro big
  specialize hz big
  have d := dv.dusk_inv h ly.torch (R.good.gate c)
    (Y := R.bright s (push g y)) (by intro i; rw [eg]; rfl) z

  have cost : (R.T n).D.offCost s p r (R.bright s x) (R.bright s (push g y)) z =
      (R.T n).D.offCost s p r (R.bright s x) (R.bright s y) z := by
    rw [Deck.offCost, d]; rfl
  rw [cost] at hz
  let z' := phaseLeg (B.phi p) l z
  have ray := lx.more lg (R.good.eyes.ray h.good h.rpos) h.tpos z
  have rel := lx.less lg R.good.eyes.rel hu z'
  rw [← R.bright_print (R.good.eyes.sees_ray h.good h.rpos) h.tpos x _
    (dv.ray_valid h.good h.rpos z) s] at ray
  rw [← R.bright_print R.good.eyes.sees_rel hu x _ (dv.rel_laws.recorded.valid z') s] at rel
  rw [show (R.T n).D.radar = R.K.radar from rfl] at hz
  linarith only [hz, bz, ray, rel]

end Carousel
end OAI.NumberTheory.Langlands.BlochKato.Pump

/-!
## Sweeping weak limits

Weak limits over sets; a common spike-cost budget passes to finite maxima.
-/

namespace OAI.NumberTheory.Langlands.BlochKato.Pump

open _root_.MeasureTheory _root_.Filter
open scoped _root_.Topology

variable {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω']
  {μ : Measure Ω} {ν : Measure Ω'} {L : Filter ℕ}

structure Sweepstar (μ : Measure Ω) (L : Filter ℕ)
    (F : ℕ → Ω → ℝ) (f : Ω → ℝ) : Prop where
  stage (n) : Integrable (F n) μ
  cost : Integrable f μ
  limit (s : Set Ω) : Tendsto (fun n => ∫ z in s, F n z ∂μ) L (𝓝 (∫ z in s, f z ∂μ))

namespace Sweepstar

lemma pull [IsFiniteMeasure μ] [SigmaFinite ν] {φ : Ω → Ω'}
    (h : Measure.QuasiMeasurePreserving φ μ ν)
    {f : Ω' → ℝ} {F : ℕ → Ω' → ℝ}
    (wf : Weakly ν L F f)
    (m : AEMeasurable f ν) (M : ∀ n, AEMeasurable (F n) ν)
    (b : ∃ B, ∀ z, |f z| ≤ B) (B : ∀ n, ∃ B, ∀ z, |F n z| ≤ B) :
    Sweepstar μ L (fun n z => F n (φ z)) (fun z => f (φ z)) := by
  have int {g : Ω' → ℝ} (mg : AEMeasurable g ν) (bg : ∃ B, ∀ z, |g z| ≤ B) :
      Integrable (g ∘ φ) μ := by
    obtain ⟨_, b⟩ := bg
    exact Integrable.of_bound (mg.comp_quasiMeasurePreserving h).aestronglyMeasurable _
      (.of_forall (fun z => b (φ z)))
  refine ⟨fun n => int (M n) (B n), int m b, fun s => ?_⟩
  let ρ := (μ.restrict s).map φ
  let w := fun z => (ρ.rnDeriv ν z).toReal
  have iw : Integrable w ν :=
    integrable_toReal_of_lintegral_ne_top (Measure.measurable_rnDeriv _ _).aemeasurable
      (Measure.lintegral_rnDeriv_lt_top _ _).ne
  have ac : ρ ≪ ν :=
    (Measure.map_mono Measure.restrict_le_self h.measurable).absolutelyContinuous.trans h.absolutelyContinuous
  have eq {g : Ω' → ℝ} (mg : AEMeasurable g ν) :
      (∫ z in s, g (φ z) ∂μ) = ∫ z, w z * g z ∂ν :=
    (integral_map h.measurable.aemeasurable (mg.mono_ac ac).aestronglyMeasurable).symm.trans
      (integral_toReal_rnDeriv_mul ac).symm
  simp only [eq m, eq (M _)]
  exact wf w iw

variable {F G : ℕ → Ω → ℝ} {f g : Ω → ℝ}

lemma zero : Sweepstar μ L (fun _ _ => 0) (fun _ => 0) :=
  ⟨fun _ => integrable_zero .., integrable_zero .., fun _ => tendsto_const_nhds⟩

lemma add (h : Sweepstar μ L F f) (j : Sweepstar μ L G g) :
    Sweepstar μ L (fun n z => F n z + G n z) (fun z => f z + g z) where
  stage n := (h.stage n).add (j.stage n)
  cost := h.cost.add j.cost
  limit s := by
    simp only [integral_add (h.stage _).integrableOn (j.stage _).integrableOn,
      integral_add h.cost.integrableOn j.cost.integrableOn]
    exact (h.limit s).add (j.limit s)

lemma mul (h : Sweepstar μ L F f) (c : ℝ) :
    Sweepstar μ L (fun n z => c * F n z) (fun z => c * f z) where
  stage n := (h.stage n).const_mul _
  cost := h.cost.const_mul _
  limit s := by
    simp only [integral_const_mul]
    exact (h.limit s).const_mul c

lemma indicator (h : Sweepstar μ L F f) {s : Set Ω} (hs : MeasurableSet s) :
    Sweepstar μ L (fun n => s.indicator (F n)) (s.indicator f) where
  stage n := (h.stage n).indicator hs
  cost := h.cost.indicator hs
  limit t := by
    simp only [integral_indicator hs, Measure.restrict_restrict hs]
    exact h.limit _

lemma congr (h : Sweepstar μ L F f) (e : f =ᵐ[μ] g) :
    Sweepstar μ L F g where
  stage := h.stage
  cost := h.cost.congr e
  limit s := by
    rw [← integral_congr_ae (ae_restrict_of_ae e)]
    exact h.limit s

lemma join (h : Sweepstar μ L F f) (j : Sweepstar μ L G g) :
    ∃ H, Sweepstar μ L H (fun z => max (f z) (g z)) ∧
      ∀ n z, H n z = F n z ∨ H n z = G n z := by
  have a := h.cost.aestronglyMeasurable
  have b := j.cost.aestronglyMeasurable
  let s := {z | b.mk g z ≤ a.mk f z}
  have m : MeasurableSet s :=
    measurableSet_le b.stronglyMeasurable_mk.measurable a.stronglyMeasurable_mk.measurable
  refine ⟨_, ((h.indicator m).add (j.indicator m.compl)).congr ?_, fun n z => ?_⟩
  · filter_upwards [a.ae_eq_mk, b.ae_eq_mk] with z hz hz'
    have e : z ∈ s ↔ g z ≤ f z := by rw [hz, hz']; rfl
    by_cases h : z ∈ s
    · simp [h, e.mp h]
    · simp [h, le_of_not_ge (mt e.mpr h)]
  · by_cases h : z ∈ s <;> simp [h]

lemma sweep {ι : Type} [Finite ι] [L.NeBot] {F : ι → ℕ → Ω → ℝ} {f : ι → Ω → ℝ}
    (h : ∀ i, Sweepstar μ L (F i) (f i)) {E : ℝ}
    (stage : ∀ᶠ n in L, ∃ e, 0 ≤ e ∧ Integrable e μ ∧
      (∫ z, e z ∂μ) ≤ E ∧ ∀ i, F i n ≤ᵐ[μ] e) :
    ∃ e, 0 ≤ e ∧ Integrable e μ ∧ (∫ z, e z ∂μ) ≤ E ∧ ∀ i, f i ≤ e := by
  classical
  have aux (s : Finset ι) : ∃ G g, Sweepstar μ L G g ∧ 0 ≤ g ∧ (∀ i ∈ s, f i ≤ g) ∧
      ∀ n z, G n z = 0 ∨ ∃ i, G n z = F i n z := by
    induction s using Finset.induction_on with
    | empty => exact ⟨_, _, zero, le_rfl, by simp, fun _ _ => Or.inl rfl⟩
    | @insert i s _ ih =>
      obtain ⟨G, g, hg, nn, b, k⟩ := ih
      obtain ⟨H, t, a⟩ := hg.join (h i)
      refine ⟨_, _, t, fun z => (nn z).trans (le_max_left ..), fun j hj z => ?_, fun n z => ?_⟩
      · rcases Finset.mem_insert.mp hj with rfl|hj
        · exact le_max_right ..
        · exact (b j hj z).trans (le_max_left ..)
      · rcases a n z with e|e
        · rw [e]; exact k n z
        · exact Or.inr ⟨_, e⟩
  let := Fintype.ofFinite ι
  obtain ⟨G, g, t, nn, b, k⟩ := aux Finset.univ
  refine ⟨g, nn, t.cost, ?_, fun i => b i (Finset.mem_univ _)⟩
  have v := t.limit Set.univ
  simp only [Measure.restrict_univ] at v
  apply le_of_tendsto v
  filter_upwards [stage] with n hn
  obtain ⟨e, ne, ie, c, l⟩ := hn
  refine (integral_mono_ae (t.stage n) ie ?_).trans c
  filter_upwards [ae_all_iff.mpr l] with z hz
  rcases k n z with u|⟨i, u⟩
  · exact u.le.trans (ne z)
  · exact u.le.trans (hz i)

end Sweepstar
end OAI.NumberTheory.Langlands.BlochKato.Pump

/-!
## Pump power

Passing the forward comparison to replica via a finite maximum-cost test, then final assembly of `Power`.
-/

namespace OAI.NumberTheory.Langlands.BlochKato.Pump

open Section Section.Fam Mark Lab EN _root_.MeasureTheory _root_.Filter
open scoped _root_.Topology

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G] {B : Surface G}
  {F : Fam B.D} [Scene F] [Gates F] {A A' : Lab finiteKit}

namespace Carousel

variable (R : Carousel F) {n : ℕ}

variable [Stack] [F.Sound] [SecondCountableTopology G] {s : Scale}
  {p : Nat.Primes} {r t : ℝ}

omit [F.Sound] [SecondCountableTopology G] in
lemma through {Ω S : Type} [MeasurableSpace Ω] [MeasurableSpace S]
    {μ : Measure Ω} {ν : Measure S}
    [IsFiniteMeasure μ] [SigmaFinite ν] [NeZero ν] [MeasurableSpace.CountablyGenerated S]
    {φ : Ω → S} (h : Measure.QuasiMeasurePreserving φ μ ν)
    {e : Eye R.X S} (he : e.Law ν)
    (ht : 0 < t) (x y : State R.Z A) (g : Gate A A) :
    Sweepstar μ UFrame.omega.f
      (fun n z => R.printSq e t (R.near x n) (push g (R.near y n)) (φ z))
      (fun z => blink (e.repl ν R.d) t x (push g y) (φ z)) := by
  have hr := R.replica_law he
  have := R.cone
  exact Sweepstar.pull h (R.push_weak he x y t g) (blink_meas hr ..)
    (fun _ => R.print_meas he ..) ⟨_, blink_bdd hr ht _ _⟩ (fun _ => ⟨_, R.print_bdd he ht _ _⟩)

lemma lenses : Lenses R.E where
  rel hx hy _ hf hw _ ht small _ big := R.glow_rel hx hy hf hw ht small big
  axis hx hy _ hp i _ ht := R.glow_axis hx hy hp i ht
  ray h _ _ _ hx hy := R.glow_ray h hx hy
  forward {s p r t} h {A x y} hx hy {u} hu l := by
    let μ := legMeasure G p
    let φ : PhasePair G p → TimeGroup G := phaseLeg (B.phi p) l
    have hp : Measure.QuasiMeasurePreserving φ μ (TimeGroup.kappa G) :=
      quasiMeasurePreserving_phaseLeg ..
    let S := {z | 2*t ≤ u * Surface.rayFactor r (φ z)}
    have m : MeasurableSet S := by
      refine measurableSet_le measurable_const (measurable_const.mul ?_)
      unfold Surface.rayFactor
      exact measurable_const.min (measurable_const.mul (Age.continuous_u.measurable.comp hp.measurable))
    let F (g : Gate A A) n := S.indicator fun z =>
      R.printSq (R.K.ray p r) t (R.near x n) (push g (R.near y n)) z +
        -2 * R.printSq R.K.rel u (R.near x n) (push g (R.near y n)) (φ z)
    let f (g : Gate A A) := S.indicator fun z =>
      blink (R.E.ray p r) t x (push g y) z + -2 * blink R.E.rel u x (push g y) (φ z)
    have w g : Sweepstar μ UFrame.omega.f (F g) (f g) :=
      ((R.through (Measure.QuasiMeasurePreserving.id _) (R.good.eyes.ray h.good h.rpos)
        h.tpos x y g).add ((R.through hp R.good.eyes.rel hu x y g).mul (-2))).indicator m
    have := Rack.gates_finite A
    have step : ∀ᶠ n in UFrame.omega.f, ∃ e, 0 ≤ e ∧ Integrable e μ ∧
        (∫ z, e z ∂μ) ≤ s (-1) ∧ ∀ g, F g n ≤ᵐ[μ] e := by
      filter_upwards [R.light hx, R.light hy] with n hx' hy'
      obtain ⟨a, ha⟩ := hx'
      obtain ⟨b, hb⟩ := hy'
      obtain ⟨e, p, i, j, h⟩ := R.glow_up h hu l ha hb
      refine ⟨e, p, i, j, fun g => ?_⟩
      filter_upwards [h g] with z hz
      by_cases q : z ∈ S
      · simp only [F, Set.indicator_of_mem q]
        linarith only [hz q]
      · simp only [F, Set.indicator_of_notMem q]
        exact p z
    obtain ⟨e, p, i, j, h⟩ := Sweepstar.sweep w step
    refine ⟨e, p, i, j, fun z g hz => ?_⟩
    specialize h g z
    simp only [f, Set.indicator_of_mem (show z ∈ S from hz)] at h
    linarith only [h]

lemma reaches (n) : Reaches R.E (R.T n).spool (R.insert n) where
  toRules := (R.T n).rules
  cheap hx := R.cheap hx
  release hf hw i _ _ hk ht deep _ _ _ hx hy hs :=
    R.release hf hw i hk ht deep hx hy hs

lemma power : Power R.E where
  toLenses := R.lenses
  spools :=
    ⟨fun n => (R.T n).spool, R.insert, R.reaches, fun x hx _ _ hk he => R.shadows x hx hk he⟩

end Carousel

theorem pressurized [Stack] : Kit.PowerAPI where
  power {G} _ _ _ _ _ _ _ _ {B F} _ _ {K} h d := by
    have := h.cart.sound
    exact Carousel.power ⟨K, h, d⟩

end OAI.NumberTheory.Langlands.BlochKato.Pump
