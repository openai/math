module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Generic.Waves.Player
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.CoreWave
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.CubePath
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Budget.Average
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Grow
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Generic.Waves

open scoped Names

open_stabilization_methods

/-!
# Leading error in the wave residual

Cd3, Cf, Xp. The final test on an episode, the wave test.

First compute scores through the delayed Ha wiring. Sensors must
ignore all modeled terms up to tiny errors: these terms are weakly
tiny, on oases where we have smooth backgrounds throughout. The
quadratic terms in reading the constraint require *joint* weakness,
but, even for voice-tagged episodes, never any joint weakness
between two variations.

Then compute scores through the reduced wave equation. Again,
despite the nonlinear computation on the model, the leading-error
term is just linearization.
-/

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

noncomputable section
section
open scoped Extensions.Matrix SmoothBranching.Ultra.UPar
open SmoothBranching SmoothBranching.Generic SmoothBranching.Generic.Waves
open Set Filter MeasureTheory SmoothBranching.Ultra Branching.Stab SmoothBranching.Stab Branching.Wedge SmoothBranching.Wedge Branching.EAlg SmoothBranching.EAlg Branching.WJ SmoothBranching.WJ
open scoped Topology ContDiff Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed SmoothBranching.FastInstances.Elementwise SmoothBranching.Weyl.Fast
sb_fix_matrix
open scoped WaveFast

namespace Rhythm
open scoped SmoothBranching.Ultra.Grow

/-! ## Scores under integration against a fixed compact test -/

local notation "Z" => V 4

variable {r : Rhythm} {K : Set Z}
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

section
variable {f g : Hy (Z → ℝ)}

lemma modest_int (hc : IsCompact K)
    (h : ∀ x : Hy Z, Ev (x ∈ K) → Modest (f x)) :
    Modest (∫ x in K, f x) :=
  Budget.Bound.norm_setIntegral (.of_forall hc.measure_lt_top)
    fun x hx => Budget.Bound.mul_left (.const _) (h x hx)

lemma close_int (hc : IsCompact K) (hf : Ev (IntegrableOn f K)) (hg : Ev (IntegrableOn g K))
    (h : ∀ x : Hy Z, Ev (x ∈ K) → Generic.Close (f x) (g x)) :
    Generic.Close (∫ x in K, f x) (∫ x in K, g x) := by
  obtain ⟨C, ht, _, e⟩ := poly.uniform_little (· ∈ K) (fun x => ‖f x - g x‖) (fun _ => 1)
    (fun x hx => .inr (h x hx))
  have b : Ev (‖(∫ x in K, f x) - ∫ x in K, g x‖ ≤ C * volume.real K) := by
    filter_upwards [e, hf, hg] with i he hf hg
    rw [← integral_sub hf hg]
    apply norm_setIntegral_le_of_norm_le_const hc.measure_lt_top
    intro x hx
    simpa using he x hx
  unfold Generic.Close
  ugrow [b, ht]

variable {X : HC (Z → ℝ)} {o e : Hy (Z → ℝ)} {p : Hy (Model (Z → ℝ))}

lemma score_int (hc : IsCompact K)
    (hx : Ev (OnCube r.axes (IntegrableOn X K)))
    (he : Ev (IntegrableOn e K))
    (hp : ∀ t, r.Part t → Ev (IntegrableOn (p t) K))
    (h : ∀ z : Hy Z, Ev (z ∈ K) →
      r.Score (X z) (o z) (fun t => p t z) (e z)) :
    r.Score (∫ z in K, X z) (∫ z in K, o z) (fun t => ∫ z in K, p t z) (∫ z in K, e z) := by
  have comm {t} (ht : t ⊆ r.axes) :
      Generic.Close (coef t (∫ z in K, X z)) (∫ z in K, coef t (X z)) :=
    .of_ev (hx.mono fun x => Box.coeff_integral _ (x.subset ht))
  have integ {t} (ht : t ⊆ r.axes) : Ev (IntegrableOn (fun z => coef t (X z)) K) :=
    hx.mono fun x => by
      simp only [coef_eq]
      exact (integrable_cdif (x.subset ht)).smul (step ^ t.card)⁻¹
  exact {
    regular := fun t ht =>
      (comm ht).modest (modest_int hc fun z hz => (h z hz).regular t ht)
    modest := modest_int hc fun z hz => (h z hz).modest
    root := by
      have eq : Ev (∀ z ∈ K, vertex ∅ (X z) = o z) :=
        ev_forall.mpr fun z => ev_imp.mpr fun hz => (h z hz).root
      exact eq.mono fun e => setIntegral_congr_fun hc.measurableSet (fun z => e z)
    lower := fun ht ne =>
      (comm ht.subset).trans (close_int hc (integ ht.subset) (hp _ ht)
        (fun z hz => (h z hz).lower ht ne))
    top := by
      have i := (hp _ r.top).and he
      exact (comm r.top.subset).trans
        ((close_int hc (integ r.top.subset) (i.mono fun a => a.1.add a.2)
          (fun z hz => (h z hz).top)).trans
            (.of_ev (i.mono fun a => integral_add a.1 a.2))) }

end

/-- Represents a sensor as a fixed test. -/
structure Ear (K : Set Z) (R : (Z → E) → ℝ) where
  compact : IsCompact K
  a : Z → E →L[ℝ] ℝ
  cd : ContDiff ℝ ∞ a
  span : tsupport a ⊆ K
  eq (f : Z → E) : ContinuousOn f K → (∫ x in K, a x (f x)) = R f

namespace Ear

variable {R : (Z → E) → ℝ} (w : Ear K R)

lemma modest (x : Hy Z) (hx : Ev (x ∈ K)) : Modest (w.a x) :=
  let ⟨_, _, n⟩ := near_of_isCompact w.compact hx
  modest_near (n.map w.cd.continuous.continuousAt)

lemma integ {f : Z → E} (hf : ContinuousOn f K) :
    IntegrableOn (fun x => w.a x (f x)) K :=
  (w.cd.continuous.continuousOn.clm_apply hf).integrableOn_compact w.compact

include w in
lemma cont {f : Hy (Z → E)} (h : ∀ x ∈ K, Fades f x) :
    Ev (ContinuousOn f K) := by
  unfold ContinuousOn
  rw [ev_forall]; intro x; rw [ev_imp]; intro hx
  obtain ⟨y, hy, n⟩ := near_of_isCompact w.compact hx
  obtain ⟨_, u, e, _⟩ := h y hy
  filter_upwards [e, n.ev (interior_mem_nhds.mpr u)] with i e m
  exact (e.continuousAt (mem_interior_iff_mem_nhds.mp m)).continuousWithinAt

lemma weak {f : Hy (Z → E)} (h : ∀ x ∈ K, Fades f x) :
    Generic.Close (∫ x in K, w.a x (f x)) 0 := by
  have van (u : Z → E) : (∫ x in K, w.a x (u x)) = ∫ x, w.a x (u x) := by
    refine setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => ?_)
    rw [image_eq_zero_of_notMem_tsupport (show x ∉ tsupport w.a from fun m => hx (w.span m))]
    rfl
  have b := Fades.test w.cd (w.compact.of_isClosed_subset (isClosed_tsupport _) w.span)
    (fun x hx => h x (w.span hx))
  simp only [van, close_zero]
  ugrow [b]

include w in
lemma silent {u : Z → E} (h : ∀ x ∈ K, u x = 0) : R u = 0 := by
  rw [← w.eq u (continuousOn_const.congr h)]
  exact (setIntegral_congr_fun w.compact.measurableSet
    (show EqOn (fun x => w.a x (u x)) (fun _ => 0) K from
      fun x hx => (congrArg _ (h x hx)).trans (map_zero _))).trans (integral_zero ..)

variable {X : HC (Z → E)} {o e : Hy (Z → E)} {p : Hy (Model (Z → E))}
include w

lemma score (hx : Ev (OnCube r.axes (ContinuousOn X K)))
    (he : Ev (ContinuousOn e K))
    (hp : ∀ t, r.Part t → ∀ x ∈ K, Fades (p t) x)
    (h : ∀ x : Hy Z, Ev (x ∈ K) →
      r.Score (X x) (o x) (fun t => p t x) (e x)) :
    r.Score (R X) (R o) 0 (R e) := by
  have ho : Ev (ContinuousOn o K) := by
    have u : Ev (EqOn o (vertex ∅ X) K) :=
      ev_forall.mpr fun x => ev_imp.mpr fun m =>
        (h x m).root.mono Eq.symm
    filter_upwards [u, hx] with i u hi using (hi.vertex (Finset.empty_subset _)).congr u
  exact (score_int (p := fun t x => w.a x (p t x)) w.compact
    (hx.mono fun hi j hj => w.integ (hi hj))
    (he.mono fun hi => w.integ hi)
    (fun t ht => (w.cont (hp t ht)).mono fun hi => w.integ hi)
    (fun x m => (h x m).map (w.modest x m))).congr
      (hx.mono fun hi j hj => w.eq _ (hi hj))
      (ho.mono fun hi => w.eq _ hi)
      (fun t ht => w.weak (hp t ht))
      (.of_ev (he.mono fun hi => w.eq _ hi))

end Ear

/-- Score with weak models through a listening region. -/
structure Heard (r : Rhythm) (K : Set Z)
    (X Y : HC (Z → E)) (o v : Hy (Z → E)) (p : Hy (Z → Model (Duo E))) (e : Hy (Z → E)) :
    Prop where
  cont : Ev (OnCube r.axes (ContinuousOn X K ∧ ContinuousOn Y K))
  cont_error : Ev (ContinuousOn e K)
  sound (x : Hy Z) (hx : Ev (x ∈ K)) :
    r.Strikes (X x, Y x) (o x, v x) (p x) (e x)
  fades (t) : r.Part t → ∀ x ∈ K, Fades (fun y => p y t) x

lemma Heard.received {X Y : HC (Z → E)} {o v : Hy (Z → E)}
    {p : Hy (Z → Model (Duo E))} {e : Hy (Z → E)} {R : (Z → E) → ℝ}
    (h : r.Heard K X Y o v p e) (w : Ear K R) :
    r.Strikes (R X, R Y) (R o, R v) 0 (R e) where
  val := by
    have cx := h.cont.mono (q := OnCube r.axes (ContinuousOn X K)) fun hi _ hj => (hi hj).1
    refine (w.score (e := fun x => r.main (e x)) (p := fun t x => (p x t).1) cx ?_
      (fun t ht x m => (h.fades t ht x m).map (.fst ..))
      (fun x m => (h.sound x m).val)).congr
        (.of_forall fun _ => rfl) (.of_forall rfl) (fun _ _ => .rfl) (.of_ev (.of_forall ?_))
    · filter_upwards [h.cont_error] with i c
      unfold main
      split
      · exact continuousOn_const
      · exact c
    · intro; unfold main; split
      · exact w.silent fun _ _ => rfl
      · rfl
  dot := by
    have cy := h.cont.mono (q := OnCube r.axes (ContinuousOn Y K)) fun hi _ hj => (hi hj).2
    refine (w.score (e := fun x => r.echo (e x)) (p := fun t x => (p x t).2) cy ?_
      (fun t ht x m => (h.fades t ht x m).map (.snd ..))
      (fun x m => (h.sound x m).dot)).congr
        (.of_forall fun _ => rfl) (.of_forall rfl) (fun _ _ => .rfl) (.of_ev (.of_forall ?_))
    · filter_upwards [h.cont_error] with i c
      unfold echo
      split
      · exact c
      · exact continuousOn_const
    · intro; unfold echo; split
      · rfl
      · exact w.silent fun _ _ => rfl
  dummy b := by
    have u : Ev (∀ x ∈ K, v x = 0) :=
      ev_forall.mpr fun x => ev_imp.mpr fun m => (h.sound x m).dummy b
    exact u.mono fun hi => w.silent hi

end Rhythm

local notation "Z" => V 4

/-! ## Sensor score -/

variable {θ : Turf} {s : Show θ} {M : Mold}
open Rhythm

namespace Grid

variable [Cusp.Engine] [Gear.Climate] [Tracks] (g : Grid s M)
include g

lemma probe_compact (n) : IsCompact (s.scene.probe n) :=
  let ⟨_, _, t⟩ := g.shape.timed
  Ha.isCompact_window.inter_right t.isClosed_sensors

lemma window_nhds {n} {x} (hx : x ∈ s.scene.probe n) :
    Ha.window s.setup.span n ∈ 𝓝 x := by
  have hki := g.ki (le_of_lt (g.cable_cap (by norm_num : (-2:ℝ) ≤ 2) (g.sensors hx.2)))
  have hs : Ha.cube ∈ 𝓝 (sp x) :=
    Metric.closedBall_mem_nhds_of_mem (by
      rw [Metric.mem_ball, dist_zero_right]
      exact ((norm_le_rad _).trans hki).trans_lt (by norm_num))
  obtain ⟨_, p, t⟩ := g.shape.timed
  have ⟨a, b⟩ := t.sensors p g.shape.span_pos hx.2
  rw [Ha.slabNo_first g.shape.span_pos hx.1.1] at a b
  have ht : Ha.first s.scene.setup.span n ∈ 𝓝 (x 0) :=
    Icc_mem_nhds (by linarith only [a,p]) (by linarith only [b,p])
  exact inter_mem ((continuous_apply 0).continuousAt ht) (continuous_sp.continuousAt hs)

end Grid

section
variable {I : Type} [Fintype I]
local notation "EL" => I → ℝ

def tapping (P : ℝ) (n : ℤ) (v : Ground (EL)) (f : Z → EL) : ℝ :=
  Ha.sample P n (fun t y => v t y ⬝ᵥ f (tx t y))

lemma tapping_ground (P n) (v : ℕ → Ground (EL)) (f : Ground (EL)) (i : ℕ) :
    tapping P n (v i) f.uncurry = Ha.senses P v f n i := by
  simp [tapping, Ha.senses]

variable [Cusp.Engine] [Gear.Climate] [Tracks]

lemma Grid.taps (g : Grid s M) {v : Ground (EL)}
    (hv : ContDiff ℝ ∞ v.uncurry)
    (hs : Ha.footprint v ⊆ s.scene.sensors) (n) :
    Nonempty (Ear (s.scene.probe n) (tapping s.setup.span n v)) := by
  let W := Ha.window s.setup.span n
  let l := (isBoundedBilinearMap_dotProduct (n := I)).toContinuousLinearMap
  let a := W.indicator (l ∘ v.uncurry)
  have hc := g.probe_compact n
  have hu : tsupport a ⊆ s.scene.probe n := by
    apply closure_minimal _ hc.isClosed
    intro x hx
    have h : x ∈ W := by
      by_contra hh
      exact hx (indicator_of_notMem hh _)
    refine ⟨h, hs ⟨subset_closure ?_, h.2⟩⟩
    intro e
    exact hx ((indicator_of_mem h _).trans ((congrArg l e).trans (map_zero _)))
  have cd : ContDiff ℝ ∞ a := by
    rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : x ∈ tsupport a
    · refine (l.contDiff.comp hv).contDiffAt.congr_of_eventuallyEq ?_
      filter_upwards [g.window_nhds (hu hx)] with y m using indicator_of_mem m _
    · exact contDiffAt_const.congr_of_eventuallyEq (notMem_tsupport_iff_eventuallyEq.mp hx)
  refine ⟨⟨hc, a, cd, hu, ?_⟩⟩
  intro f hf
  have z : ∀ x ∈ W \ s.scene.probe n,
      a x (f x) = 0 := by
    intro x hx
    rw [image_eq_zero_of_notMem_tsupport (show x ∉ tsupport a from fun m => hx.2 (hu m))]
    rfl
  have m := Ha.isCompact_window.measurableSet (s := W)
  have i : IntegrableOn (fun x => a x (f x)) W :=
    ((cd.continuous.continuousOn.clm_apply hf).integrableOn_compact hc)
      |>.of_forall_sdiff_eq_zero m z
  rw [← setIntegral_eq_of_subset_of_forall_sdiff_eq_zero m
    (show s.scene.probe n ⊆ W from inter_subset_left) z]
  refine (Laser.integral_txProd i).trans (Ha.sample_congr (f := fun t y =>
    a (tx t y) (f (tx t y))) ?_)
  intro t ht y hy
  rw [show a (tx t y) = l (v.uncurry (tx t y)) from
    indicator_of_mem (Ha.tx_mem_window.mpr ⟨ht,hy⟩) _, Ground.uncurry_tx]
  rfl

lemma Grid.sense (g : Grid s M) {r : Rhythm} {v : ℕ → Ground (EL)}
    {X Y : HC (Ground (EL))} {o u e : Hy (Ground (EL))}
    {p : Hy (Z → Model (Duo (EL)))} {n : ℤ} (i : ℕ)
    (h : r.Heard (s.scene.probe n) X.uncurry Y.uncurry o.uncurry u.uncurry p e.uncurry)
    (hv : ContDiff ℝ ∞ (v i).uncurry)
    (hs : Ha.footprint (v i) ⊆ s.scene.sensors) :
    r.Strikes (Ha.senses s.setup.span v X n i, Ha.senses s.setup.span v Y n i)
      (Ha.senses s.setup.span v o n i, Ha.senses s.setup.span v u n i)
      0 (Ha.senses s.setup.span v e n i) := by
  simp only [← tapping_ground]
  exact h.received (g.taps hv hs n).some

end

namespace Rhythm

/-! ## Weakness and prolongation -/

variable {E F : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- On multiplying two first-order probes we budget weakness only
on the three pairs not involving two tangents. -/
structure Blush (p : Hy (Z → Model (Duo E))) (x : Z) : Prop where
  fades (t : Finset ℕ) : Fades (fun y => p y t) x
  both (b : E →L[ℝ] E →L[ℝ] ℝ) :
    Fades (fun y => b (p y {0}).1 (p y {1}).1) x
  left (b : E →L[ℝ] E →L[ℝ] ℝ) :
    Fades (fun y => b (p y {0}).2 (p y {1}).1) x
  right (b : E →L[ℝ] E →L[ℝ] ℝ) :
    Fades (fun y => b (p y {0}).1 (p y {1}).2) x

variable {p : Hy (Z → Model (Duo E))} {x : Z}

lemma Blush.map (h : Blush p x) (L : E →L[ℝ] F) :
    Blush (fun y t => Rhythm.both L (p y t)) x where
  fades t := (h.fades t).map (L.prodMap L)
  both b := h.both (b.bilinearComp L L)
  left b := h.left (b.bilinearComp L L)
  right b := h.right (b.bilinearComp L L)

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] {f : E → F}
  {o : Z → Duo E}

lemma Blush.send (h : Blush p x)
    (ho : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ o y)
    (hf : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ f (o y).1) (t) :
    Fades (fun y => send (lift f) (o y) (p y) t) x := by
  unfold Rhythm.send
  have l : Fades (fun y => fderiv ℝ (lift f) (o y) (p y t)) x := by
    apply (h.fades t).smooth
    filter_upwards [ho,hf] with y ho hf
    have g : ContDiffAt ℝ ∞ (lift f) (o y) :=
      (hf.comp _ contDiffAt_id.fst).prodMk
        (((hf.fderiv_right (by simp)).comp _ contDiffAt_id.fst).clm_apply contDiffAt_id.snd)
    exact (g.fderiv_right (by simp)).comp y ho
  by_cases ht : t = two
  · simp only [ite_eq_left ht]
    let B := fderiv ℝ (fderiv ℝ f)
    have b : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ B (o y).1 :=
      hf.mono fun _ u => (u.fderiv_right (m := ∞) (by simp)).fderiv_right (by simp)
    have b0 : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ (fun y => B (o y).1) y :=
      (b.and ho).mono fun y e => e.1.comp y e.2.fst
    have b1 : ∀ᶠ y in 𝓝 x,
        ContDiffAt ℝ ∞ (fun y => fderiv ℝ B (o y).1 (o y).2) y :=
      (b.and ho).mono fun y e =>
        ((e.1.fderiv_right (by simp)).comp y e.2.fst).clm_apply e.2.snd
    apply l.add
    have q := (Fades.bilinear h.both b0).prod ((Fades.bilinear h.right b0).add
      ((Fades.bilinear h.left b0).add (Fades.bilinear h.both b1)))
    refine q.congr (U := {y | ContDiffAt ℝ ∞ f (o y).1}) hf (.of_forall ?_)
    intro i y hy
    exact lift_second ((show ContDiffAt ℝ ∞ f (o y).1 from hy).of_le (by decide)) _ _
  · simpa only [ite_eq_right ht, add_zero] using l

end Rhythm

/-! ## Relevant sensors

For outputs on one period we can use read windows through the one
starting at the last endpoint. These are within the wider interval
used in the score tests.
-/

variable [Cusp.Engine] [Gear.Climate] [Tracks]

def Audible (s : Show θ) (n : ℤ) : Prop :=
  Ha.first s.setup.span n ⊆ Ioo (-s.P) (2*s.P)

lemma Grid.audible (g : Grid s M) {t : Hy ℝ} (ht : Ev (t ∈ s.slab)) :
    ∃ n : ℤ, Audible s n ∧ Ev (Ha.slabNo s.setup.span t = n) := by
  have h : s.setup.Periodic s.P := g.base_on.studio.periodic.setup
  let b := s.setup.span
  have pb : 0 < b := h.span_pos
  have le : b ≤ s.P := by
    have r : (1:ℝ) ≤ s.setup.reps s.P := by exact_mod_cast h.reps_pos
    exact (le_mul_of_one_le_left pb.le r).trans_eq h.reps
  have mono : Monotone (Ha.slabNo b) := fun _ _ a =>
    Int.floor_mono (div_le_div_of_nonneg_right a pb.le)
  obtain ⟨n, hn, p⟩ := near_of_isCompact isCompact_Icc (x := Ha.slabNo b t)
    (ht.mono fun e => show Ha.slabNo b t ∈ Icc (Ha.slabNo b 0) (Ha.slabNo b s.P)
      from ⟨mono e.1, mono e.2⟩)
  refine ⟨n, ?_, p.ev ((isOpen_discrete ({n} : Set ℤ)).mem_nhds rfl)⟩
  have np : 0 ≤ (n:ℝ) := by
    have a := hn.1
    simp only [Ha.slabNo, zero_div, Int.floor_zero] at a
    exact_mod_cast a
  have l : n * b ≤ s.P :=
    (mul_le_mul_of_nonneg_right (Int.cast_le.mpr hn.2) pb.le).trans (Ha.slabNo_le pb _)
  exact fun _ hx => ⟨((neg_neg_of_pos g.pos).trans_le (mul_nonneg np pb.le)).trans_le hx.1,
    hx.2.trans_lt (show n*b + b/2 < 2*s.P by linarith only [l,pb,le])⟩

lemma Trim.hears (g : Trim s M) {n} (h : Audible s n) {x : Hy Z}
    (hx : Ev (x ∈ s.scene.probe n)) : g.Lit x := by
  obtain ⟨y, hy, p⟩ := near_of_isCompact (g.probe_compact _) hx
  exact g.sensor ⟨_, h hy.1.1, p.map (continuous_apply 0).continuousAt⟩ hx.right

lemma Grid.envBase (g : Grid s M) : ContDiff ℝ ∞ s.scene.envBase.uncurry :=
  (g.shape.smooth.envBase (k := ⊤)).cd

namespace Note

variable (g : Grid s M) {σ : Take θ} {o : Song θ} {v : Voice} {w : ℂ}
  (h : Note s.toTake σ v w o)
include h

omit [Gear.Climate] in
lemma one (K) : Ha.OneNear K σ.u :=
  fun _ _ => (h.on.smooth.of_le (by unfold Turf.xt; upar at h.on.valid.tower)).at trivial

omit [Gear.Climate] in
lemma done [LawAPI] (K) : Ha.OneNear K o.u :=
  fun _ _ => (h.tune.smooth.of_le (by unfold Turf.xt; upar at h.on.valid.tower)).at trivial

include g

lemma listen (n) : Ha.orthodox.ListenOK s.scene σ.u (s.scene.probe n) where
  one := h.one _
  cd x hx := by
    rw [Ground.uncurry_j1]
    exact Reduced.C_cd contDiffAt_id
      (h.on.studio.good _ _ (g.ki (le_of_lt (g.cable_cap (by norm_num) (g.sensors hx.2)))))

end Note

namespace Episode

local notation "G" => Ten ℝ
variable (c : Episode s M) {n : ℤ}

lemma one (h : Audible s n) : Ev (Ha.OneNear (s.scene.probe n) c.error.u) := by
  unfold Ha.OneNear
  rw [ev_forall]
  intro x
  rw [ev_imp]
  intro hx
  exact (c.field_m (by have := c.high; omega) (c.g.hears h hx).now).cd

lemma heard_u [LawAPI] (h : Audible s n) :
    c.r.Heard (s.scene.probe n)
      c.σ.u.uncurry c.song.u.uncurry s.u.uncurry c.cue.u.uncurry
      (fun x t => ((c.wave t).uncurry x, (c.echo t).uncurry x)) c.error.u.uncurry where
  cont := c.notes.mono fun e _ hj =>
    ⟨fun x hx => ((e hj).one _ x hx).continuousAt.continuousWithinAt,
     fun x hx => ((e hj).done _ x hx).continuousAt.continuousWithinAt⟩
  cont_error := (c.one h).mono fun e x hx => (e x hx).continuousAt.continuousWithinAt
  sound _ hx := (c.score (c.g.hears h hx)).value
  fades t _ _ hx :=
    let b := c.g.bright (c.g.sensors hx.2)
    ((c.wave_energy t).fades b).prod ((c.echo_energy t).fades b)

/-! ## Local constraint -/

abbrev Bare := Reduced.Param × Jet1 G

@[reducible] local instance (priority := 1002) : NormedAddCommGroup Bare := by infer_instance
@[reducible] local instance (priority := 1002) : NormedSpace ℝ Bare := by infer_instance

def listened (s : Show θ) (u : Field) (x : Z) : Bare :=
  (s.scene.envBase.uncurry x, u.j1.uncurry x)

def listen_in (u : Field) (x : Z) : Bare :=
  (0, u.j1.uncurry x)

def lowRoot (x : Z) : Duo Bare :=
  (listened s s.u x, listen_in c.cue.u x)

def lowProbe : Hy (Z → Model (Duo Bare)) :=
  fun x t => ((0, j1 (c.wave t).uncurry x), (0, j1 (c.echo t).uncurry x))

lemma blush {x : Z} (hx : x ∈ s.scene.sensors) : Blush c.lowProbe x := by
  have b := c.g.bright (c.g.sensors hx)
  have v := c.g.valid
  have m := c.g.built
  have a : Blush (fun y t => (j1 (c.wave t).uncurry y, j1 (c.echo t).uncurry y)) x :=
    { fades := fun t => ((c.wave_energy t).fades1 v m b).prod ((c.echo_energy t).fades1 v m b)
      both := fun p => c.pair.both.cross p x b
      left := fun p => c.tag.both.left c.w p x b
      right := fun p => c.tag.both.right c.w p x b }
  exact a.map (F := Bare) (.inr ..)

lemma low_score {x : Hy Z} (hx : c.g.Lit x) :
    c.r.Strikes (listened s c.σ.u x, listen_in c.song.u x)
      (c.lowRoot x) (c.lowProbe x) (listen_in c.error.u x) := by
  obtain ⟨_, _, p⟩ := hx.anchor
  have m := modest_near (p.map c.g.envBase.continuous.continuousAt)
  simp only [lowRoot, listened, listen_in, Ground.uncurry_j1]
  exact (Strikes.const (m.pair (.const 0)) (fun _ => .of_forall rfl)).pair
    ((c.score hx).apply (m := 0) .j1 (by have := c.high; omega)).value

variable [RegularityAPI] [MoldAPI]

lemma via_oasis {x} (hx : x ∈ s.scene.sensors) :
    ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ c.lowRoot y ∧
      ContDiffAt ℝ ∞ Reduced.C (c.lowRoot y).1 := by
  obtain ⟨_, _, fit⟩ := c.g.built.fit
  have o : IsOpen (M.D s.view 2 2) :=
    (fit.roomy_D (by norm_num) (by norm_num)).isOpen
  filter_upwards [o.mem_nhds (c.g.oasis (c.g.sensors hx))] with y hy
  unfold lowRoot listened listen_in
  rw [Ground.uncurry_j1, Ground.uncurry_j1]
  have d := c.g.sounds.away.std_contDiffAt hy
  have d' := (c.g.sounds_song (c.tag.song c.w)).away.std_contDiffAt hy
  exact ⟨(c.g.envBase.contDiffAt.prodMk (j1_cd d (by simp))).prodMk
      (contDiffAt_const.prodMk (j1_cd d' (by simp))),
    Reduced.C_cd contDiffAt_id (Test.good_here c.g.toVocal hy.1)⟩

def localProbe : Hy (Z → Model (Duo (Vec ℝ))) :=
  fun x => send (lift Reduced.C) (c.lowRoot x) (c.lowProbe x)

lemma heard_C [LawAPI] (h : Audible s n) :
    c.r.Heard (s.scene.probe n)
      (s.scene.localC c.σ.u).uncurry (s.scene.dlocalC c.σ.u c.song.u).uncurry
      (s.scene.localC s.u).uncurry (s.scene.dlocalC s.u c.cue.u).uncurry c.localProbe
      (s.scene.dlocalC s.u c.error.u).uncurry := by
  have sm : s.scene.Smooth 1 := c.g.shape.smooth.of_le le_top
  exact {
    cont := c.notes.mono fun e _ hj =>
      let l := (e hj).listen c.g.toGrid n
      ⟨fun x hx => (l.localC sm x hx).continuousWithinAt,
       fun x hx => ((l.feed sm).dlocalC ((e hj).done _) x hx).continuousWithinAt⟩
    cont_error := (c.one h).mono fun e x hx =>
      (((c.note.listen c.g.toGrid n).feed sm).dlocalC e x hx).continuousWithinAt
    sound := fun x hx =>
      let ⟨_, hy, p⟩ := near_of_isCompact (c.g.probe_compact _) hx
      let ⟨d, f⟩ := (c.via_oasis hy.2).self_of_nhds
      (c.low_score (c.g.hears h hx)).push
        (room_near (p.map d.fst.continuousAt) (f.of_le (by decide)))
    fades := fun _ _ _ hx =>
      let ⟨a,b⟩ := eventually_and.mp (c.via_oasis hx.2)
      (c.blush hx.2).send a b _ }

end Episode

/-! ## Through actuators -/

namespace Rhythm

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {r : Rhythm}

omit [Cusp.Engine] [Gear.Climate] [Tracks] in
lemma strikes_add {X X' : HC (Duo E)} {o o' : Hy (Duo E)} {e e' : Hy E}
    (h : r.Strikes X o 0 e) (k : r.Strikes X' o' 0 e') :
    r.Strikes (X+X') (o+o') 0 (e+e') := by
  simpa only [add_zero] using h.add k

omit [Cusp.Engine] [Gear.Climate] [Tracks] in
lemma strikes_push {x : Hy Z} {P : ℝ} {n : ℤ}
    {u v : HC (Ha.Slots ℝ)} {a b c : Hy (Ha.Slots ℝ)}
    (N : ℕ) {L : ℕ → Ground E}
    (h : ∀ i, r.Strikes (u n i, v n i) (a n i, b n i) 0 (c n i))
    (hn : Ev (Ha.slabNo P (x 0) = n))
    (hl : ∀ i, Modest ((L i).uncurry x)) :
    r.Strikes ((Ha.push P N L u).uncurry x, (Ha.push P N L v).uncurry x)
      ((Ha.push P N L a).uncurry x, (Ha.push P N L b).uncurry x) 0
      ((Ha.push P N L c).uncurry x) := by
  let m : Hy ℤ := Ha.slabNo P (x 0)
  induction N with
  | zero =>
    simp only [Ground.uncurry, Ha.push, Finset.range_zero, Finset.sum_empty]
    exact Strikes.const (.const _) (fun _ => .of_forall rfl)
  | succ i ih =>
    let l : Hy (ℝ →L[ℝ] E) := (ContinuousLinearMap.lsmul ℝ ℝ (E := E)).flip ((L i).uncurry x)
    have ml : Modest l := (Modest.const (ContinuousLinearMap.lsmul ℝ ℝ (E := E)).flip).app (hl i)
    have d : r.Strikes (u m i, v m i) (a m i, b m i) 0 (c m i) :=
      (h i).congr
        (hn.mono fun g _ _ => congrArg (fun j => (u j i, v j i)) g.symm)
        (hn.mono fun g => congrArg (fun j => (a j i, b j i)) g.symm)
        (fun _ _ => .rfl)
        (.of_ev (hn.mono fun g => congrArg (fun j => c j i) g.symm))
    have e := (d.map ml).adjust (P' := 0) (fun _ _ =>
      .of_ev (.of_forall (Prod.ext (map_zero _) (map_zero _))))
    simp only [Ground.uncurry, Ha.push, Finset.sum_range_succ]
    exact strikes_add ih e

end Rhythm

lemma Grid.act (g : Grid s M) (a : Ha.Signals ℝ) :
    s.scene.act a =
      Ha.push s.setup.span s.setup.nx s.scene.XWire a.x +
      Ha.push s.setup.span s.setup.nc s.scene.CWire a.c := by
  have k : s.scene.setup.na = 0 := g.base_on.studio.setup.no_alloc
  have e : s.scene.scaleWire = 0 := by
    have e : s.scene.paint.send = 0 := by rw [g.base_on.shrink]; rfl
    funext t y
    rw [Ha.Scene.scaleWire, e]
    simp [Ground.j1]
    change grad (0 : Z → Vec ℝ) _ = _
    funext i; simp [grad, pd]
  rw [Ha.Scene.act, k, e]
  funext t y
  simp [Ha.push]

omit [Cusp.Engine] [Gear.Climate] [Tracks] in
lemma Rhythm.strikes_mix {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {r : Rhythm} {X X' Y Y' : HC (Ground E)} {o o' v v' e e' : Hy (Ground E)} {x : Hy Z}
    (h : r.Strikes (X.uncurry x, Y.uncurry x) (o.uncurry x, v.uncurry x) 0 (e.uncurry x))
    (k : r.Strikes (X'.uncurry x, Y'.uncurry x) (o'.uncurry x, v'.uncurry x) 0 (e'.uncurry x)) :
    r.Strikes ((X+X').uncurry x, (Y+Y').uncurry x)
      ((o+o').uncurry x, (v+v').uncurry x) 0 ((e+e').uncurry x) :=
  strikes_add h k

lemma Grid.act_strikes (g : Grid s M)
    {u v : HC (Ha.Signals ℝ)} {a b d : Hy (Ha.Signals ℝ)}
    {x : Hy Z} {y : Z} (p : Near (𝓝 y) x)
    {n : ℤ} (hn : Ev (Ha.slabNo s.setup.span (x 0) = n))
    {r : Rhythm}
    (hx : ∀ i, r.Strikes (u.x n i, v.x n i) (a.x n i, b.x n i) 0 (d.x n i))
    (hc : ∀ i, r.Strikes (u.c n i, v.c n i) (a.c n i, b.c n i) 0 (d.c n i)) :
    r.Strikes ((s.scene.act u).uncurry x, (s.scene.act v).uncurry x)
      ((s.scene.act a).uncurry x, (s.scene.act b).uncurry x)
      0 ((s.scene.act d).uncurry x) := by
  simp only [g.act]
  have m := g.shape.smooth
  exact strikes_mix
    (strikes_push s.setup.nx (L := s.scene.XWire) hx hn fun i =>
      modest_near (p.map (m.XWire (k := ⊤) i).cd.continuous.continuousAt))
    (strikes_push s.setup.nc (L := s.scene.CWire) hc hn fun i =>
      modest_near (p.map (m.CWire i).cd.continuous.continuousAt))

omit [Cusp.Engine] [Gear.Climate] [Tracks] in
lemma Rhythm.strikes_offset {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {r : Rhythm} {X Y : HC E} {o v e z : Hy E}
    (m : Modest z) (h : r.Strikes (X,Y) (o,v) 0 e) :
    r.Strikes (z+X,Y) (z+o,v) 0 e := by
  simpa only [Prod.mk_add_mk, zero_add] using
    strikes_add (Strikes.const (m.pair (.const 0)) (fun _ => .of_forall rfl)) h

omit [Cusp.Engine] [Gear.Climate] [Tracks] in
lemma Rhythm.strikes_base {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {r : Rhythm} {X Y : HC (Ground E)} {o v e z : Hy (Ground E)} {x : Hy Z}
    (m : Modest (z.uncurry x))
    (h : r.Strikes (X.uncurry x, Y.uncurry x) (o.uncurry x, v.uncurry x) 0 (e.uncurry x)) :
    r.Strikes ((z+X).uncurry x, Y.uncurry x)
      ((z+o).uncurry x, v.uncurry x) 0 (e.uncurry x) :=
  strikes_offset m h

namespace Episode

variable (c : Episode s M) {x : Hy Z}

lemma env [RegularityAPI] [MoldAPI] [LawAPI]
    (hx : c.g.Lit x) (ht : Ev (x 0 ∈ s.slab)) :
    c.r.Strikes ((s.scene.env c.σ.u).uncurry x, (s.scene.denv c.σ.u c.song.u).uncurry x)
      ((s.scene.env s.u).uncurry x, (s.scene.denv s.u c.cue.u).uncurry x) 0
      ((s.scene.denv s.u c.error.u).uncurry x) := by
  obtain ⟨_, _, p⟩ := hx.anchor
  obtain ⟨n, ha, e⟩ := c.g.audible ht
  have m := c.g.shape.smooth.setup
  exact strikes_base (modest_near (p.map c.g.envBase.continuous.continuousAt))
    (c.g.act_strikes (u := s.scene.signals c.σ.u)
      (v := s.scene.dsignals c.σ.u c.song.u)
      (a := s.scene.signals s.u)
      (b := s.scene.dsignals s.u c.cue.u)
      (d := s.scene.dsignals s.u c.error.u)
      p e
      (fun i => c.g.sense i (c.heard_u ha) (m.recvX i).cd
        (fun _ h => .inl (s.setup.recvX_subset i h)))
      (fun i => c.g.sense i (c.heard_C ha) (m.recvC i).cd
        (fun _ h => .inl (s.setup.recvC_subset i h))))

end Episode

/-! ## Wave algebra -/

namespace Test

omit [Cusp.Engine] [Gear.Climate] [Tracks]
open ContinuousLinearMap
local notation "R" => Reduced.form.resid
local notation "J" => Jet2 (Ten ℝ)
variable {z : State}

lemma early (h : Reduced.Good z.2.1.1) (j : J) :
    fderiv ℝ R z (input j) = (Reduced.form.lin z).resid j :=
  (Form.smoothAt.lin_resid (Reduced.form_smoothAt h) j).symm

lemma early_dot (h : Reduced.Good z.2.1.1) (u : State) (j : J) :
    fderiv ℝ (fderiv ℝ R) z u (input j) =
      (fderiv ℝ Reduced.form.lin z u).resid j := by
  let L := apply ℝ (Ten ℝ) (input j)
  let B := (apply ℝ (Ten ℝ) j).comp (LC.residL ..)
  have d := (smooth_resid h).fderiv_right (m := 1) (by decide)
  have lc : ContDiffAt ℝ ∞ Reduced.form.lin z :=
    Form.smoothAt.lin (Reduced.form_smoothAt h)
  exact deriv_square (d.differentiableAt one_ne_zero) (lc.differentiableAt (by decide)) L B
    ((continuous_snd.fst.fst.continuousAt.eventually
      (Reduced.isOpen_good.eventually_mem h)).mono fun _ h => early h j) u

lemma late_dot (h : Reduced.Good z.2.1.1) (u : State) (j k : J) :
    fderiv ℝ (fderiv ℝ (fderiv ℝ R)) z u (input j) (input k) =
      fderiv ℝ H z u j k := by
  have d := ((smooth_resid h).fderiv_right (m := ∞) (by simp)).fderiv_right
    (m := 1) (by decide)
  rw [H_eq, ((pull input input).hasFDerivAt.comp z
    (d.differentiableAt one_ne_zero).hasFDerivAt).fderiv]
  rfl

lemma wave_one (h : Reduced.Good z.2.1.1) (u : State) (a b : J) :
    fderiv ℝ (lift R) (z,u) (input a, input b) =
      ((Reduced.form.lin z).resid a, (Reduced.form.lin z).resid b +
        (fderiv ℝ Reduced.form.lin z u).resid a) := by
  rw [lift_deriv ((smooth_resid h).of_le (by decide)), ← early h, ← early h,
    ← early_dot h]; rfl

lemma wave_two (h : Reduced.Good z.2.1.1) (u : State) (a b c d : J) :
    fderiv ℝ (fderiv ℝ (lift R)) (z,u) (input a, input b) (input c, input d) =
      (H z a c, fderiv ℝ H z u a c + H z b c + H z a d) := by
  rw [lift_second ((smooth_resid h).of_le (by decide)), ← late_dot h,
    add_comm _ (H z a d), add_comm _ (H z b c)]
  rfl

end Test

/-! ## The wave test -/

local notation "R" => Reduced.form.resid

def page0 (S : Ha.Scene) (u : Field) (x : Z) : Test.State :=
  ((S.env u).uncurry x, u.j2.uncurry x)

def dpage (S : Ha.Scene) (u v : Field) (x : Z) : Test.State :=
  ((S.denv u v).uncurry x, v.j2.uncurry x)

def pageJet (S : Ha.Scene) (u v : Field) (x : Z) : Duo Test.State :=
  (page0 S u x, dpage S u v x)

lemma Grid.lin (g : Grid s M) (f : Field) (x : Z) :
    (s.linF true f).uncurry x =
      fderiv ℝ R (page0 s.scene s.u x) (dpage s.scene s.u f x) := by
  rw [g.linF]
  rfl

omit [Cusp.Engine] [Gear.Climate] [Tracks] in
lemma lift_page (S : Ha.Scene) (u v : Field) (x : Z) :
    lift R (pageJet S u v x) = (S.F u (x 0) (sp x), S.dF u v (x 0) (sp x)) :=
  rfl

lemma Note.wave [LawAPI] (g : Grid s M)
    {σ : Take θ} {o : Song θ} {v : Voice} {w : ℂ}
    (h : Note s.toTake σ v w o) {x : Z} (hx : sp x ∈ Ha.ki) :
    lift R (pageJet s.scene σ.u o.u x) = 0 := by
  have e : σ.scene = s.scene :=
    h.on.shrink.trans ((congrArg Ha.Setup.shrink h.setup).trans g.base_on.shrink.symm)
  have f : σ.F (x 0) (sp x) = 0 := h.on.eqn _ hx
  have d : σ.linF true o.u (x 0) (sp x) = 0 := by
    rw [h.tune.eqn _ trivial hx, h.unforced]; rfl
  simp [Take.F, Take.linF, Take.dF, h.off, e] at f d
  rw [lift_page, f, d]; rfl

namespace Episode

variable (c : Episode s M)

def scoreModel (x : Hy Z) : Hy (Model (Duo Test.State)) :=
  fun t => (Test.input (j2 (c.wave t).uncurry x), Test.input (j2 (c.echo t).uncurry x))

variable {x : Hy Z}

lemma score_wave [MoldAPI] [RegularityAPI] [LawAPI]
    (hx : c.g.Lit x) (ht : Ev (x 0 ∈ s.slab)) :
    c.r.Strikes (pageJet s.scene c.σ.u c.song.u x)
      (pageJet s.scene s.u c.cue.u x) (c.scoreModel x)
      (dpage s.scene s.u c.error.u x) := by
  simp only [pageJet, page0, dpage, Ground.uncurry_j2]
  exact (c.env hx ht).pair
    ((c.score hx).apply (m := 0) .j2 (by have := c.high; omega)).value

lemma space (hx : c.g.Lit x) : Ev (sp x ∈ Ha.ki) :=
  hx.here.1.mono fun h => c.g.ki ((show M.f _ < 1 from h).le.trans (by norm_num))

lemma good (hx : c.g.Lit x) : Ev (Reduced.Good (page0 s.scene s.u x).2.1.1) :=
  (c.space hx).mono fun h => c.g.base_on.studio.good _ _ h

lemma wave_room (hx : c.g.Lit x) :
    Room 4 R (page0 s.scene s.u x) := by
  obtain ⟨y, hy, p⟩ := hx.anchor
  have g : Reduced.Good (page0 s.scene s.u y).2.1.1 :=
    Test.good_here c.g.toVocal ((show M.f _ < 1 from hy).trans (by norm_num))
  have m := (c.g.shape.env (k := ⊤) Ha.orthodox s.u).cd.continuous
  have d : ContDiffAt ℝ 2 s.u.uncurry y :=
    (c.basic.smooth.of_le (by unfold Turf.xt; upar at c.g.valid.tower : 2 ≤ _)).at trivial
  have i : ContinuousAt s.u.j2.uncurry y := by
    rw [Ground.uncurry_j2]; exact (j2_cd (m := 0) d (by decide)).continuousAt
  exact room_near (p.map (m.continuousAt.prodMk i)) ((Test.smooth_resid g).of_le (by decide))

def reply (x : Hy Z) : Hy (Model (Duo (Ten ℝ))) :=
  send (lift R) (pageJet s.scene s.u c.cue.u x) (c.scoreModel x)

lemma read_root (y : Z) :
    pageJet s.scene s.u c.cue.u y = (Test.state s.toTake y, Test.dstate s.toTake c.cue y) := by
  refine Prod.ext rfl ?_
  exact Prod.ext rfl (congrFun (Ground.uncurry_j2 _) y)

lemma reply_one (hx : c.g.Lit x) (i : ℕ) :
    Generic.Close (c.reply x {i})
      (Test.residual s.toTake (c.wave {i}) x,
        Test.dresidual s.toTake c.cue (c.wave {i}) (c.echo {i}) x) := by
  simp only [reply, send_single, read_root]
  exact Close.of_ev ((c.good hx).mono fun g => Test.wave_one g _ _ _)

lemma reply_two (hx : c.g.Lit x) :
    Generic.Close (c.reply x two)
      (Test.residual s.toTake c.f x + Test.bill s.toTake c.a.2 c.b.2 x,
        Test.dresidual s.toTake c.cue c.f (c.df c.w) x +
          Test.dbill s.toTake c.cue c.a.2 c.b.2 (c.da c.w) (c.db c.w) x) := by
  simp only [reply, send_two, read_root, scoreModel]
  refine Close.of_ev ((c.good hx).mono ?_)
  intro _ g
  change Reduced.Good (Test.state s.toTake x).2.1.1 at g
  rw [Test.wave_one g, Test.wave_two g]
  rfl

lemma reply_tiny (hx : c.g.Lit x) {t} (ht : c.r.Part t) :
    Generic.Close (c.reply x t) 0 := by
  rcases ht.cases with rfl|rfl|rfl
  · exact (c.reply_one hx 0).trans ((c.pair.left.tiny hx.here).pair (c.tag.left.tiny c.w hx.here))
  · exact (c.reply_one hx 1).trans ((c.pair.right.tiny hx.here).pair (c.tag.right.tiny c.w hx.here))
  · exact (c.reply_two hx).trans ((c.pair.both.tiny hx.here).pair (c.tag.both.tiny c.w hx.here))

lemma wave_ok [MoldAPI] [RegularityAPI] [LawAPI] : c.Wave := by
  intro x hx ht
  simp only [c.g.lin]
  refine ((c.score_wave hx ht).push (c.wave_room hx)).extract
    ((Close.of_ev ?_).trans (c.reply_tiny hx c.r.top).symm)
  filter_upwards [c.notes, c.space hx] with i h m
  exact (coef_congr (fun _ j => (h j).wave c.g.toGrid m)).trans (coef_zero _)

end Episode

/-! ## Provider for comparison -/

public theorem makeCompareAPI [Cal.SiteCore] [Cal.SiteData] [Stage]
    [Cusp.EmitAPI] [Cusp.LocatorAPI] [LawAPI] [StoryAPI] [LatchAPI] [PaletteAPI]
    [StateAPI] [PinAPI] [Life.LifeAPI]
    [Green.Fast] [Green.Cold] [Green.Dichotomy]
    [MoldAPI] [RegularityAPI] [Ground.RegAPI] [Ha.PanelAPI] [Ha.StateAPI] :
    @CompareAPI _ _ _ makeCut :=
  compareOfResolution fun c => c.capture c.wave_ok c.slots_ok c.playback_ok

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] Stabilization.Branching.Generic.Waves.makeCompareAPI

end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Generic.Waves
