module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Det.PhaseGeometry
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Det.PhaseResonance
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Det.Campaign
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Det.Spark

/-!
# The amplitude of a chime

Evaluation and estimates of the leading collision contribution
(`Resonance.note`), and basic consequences for the readout.
See ADS jfabric and F E5b. The final part, “Sounding the chimes”,
completes liftability and simultaneous readout. Together with
`Spark`, this replaces the sampling and distribution estimates
by one finite bilinear-phase argument in the shadows.

Recall the minority action symbol at an event (`tap`). This uses
the actual K metric, momenta and polarizations; in particular we
are not assuming exact conservation. But its denominators are
controlled by the geometry, so we can pass to shadows, with the
conservation identities now available there. The rational
operations also give price regularity and liftability.

* Appreciable denominators; transferring to an exact amplitude.
* Slow variation of the tap.
* Putting back the stationary-phase factor and leaf normalizations:
  our amplitude `timbre`. Limited; bright for targeted events.
  Liftable and price-Lipschitz.
* Readout scores (`Player`), representing the tracks and tints.
  Limitedness and stability; provider `resonanceTheory`.
* Chirp displacement law (`beats`, `shift_track`): when chirping
  the levels, each collision contributes a fixed amplitude times
  an oscillation, with negligible error; different collisions at
  a score have different mixed phase curvature, and the same is
  true of different tuples in a Latin arrangement.
* Masks, for a ping and for a Latin readout (clearing the
  alternating sum of ratios so we can work linearly).
  Recovery of coefficient estimates from the mask signal
  ("heard") suffices for our respective readouts.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Det

set_option autoImplicit false

noncomputable section

section

open ZoomCalc Beam Hits Resonance
open scoped Matrix

variable [Zoom] {N : ℕ}

/-- Denominator bounds in the action recursion of `Resonance.partialAction`. -/
structure Soundboard (g : KM) (P : Leaf N → Tree.V KC) : Prop where
  metric : Bright g.det
  mass {I} : I ⊆ all → I ∈ minor → 2 ≤ I.card →
    Bright (Tree.sq g (Tree.mom P I))
  gauge_denominator {I} : I ⊆ all → I ∈ minor → 2 ≤ I.card → Bright (Tree.mom P I 1)

theorem Resonance.Bright.ne_sh {x : KC} {y} (h : Bright x) (hx : Shadows x y) : y ≠ 0 :=
  let ⟨_, g, n⟩ := h
  (g.uniq hx) ▸ n

namespace Negative

variable {g : KM} {P : Leaf N → Tree.V KC} {H : Leaf N → KM}
variable {G : Tree.M ℂ} {Q : Leaf N → Tree.V ℂ} {L : Leaf N → Tree.M ℂ}
variable (s : Soundboard g P) (hg : Shadows g G) (hp : Shadows P Q)
include s hg hp

theorem sq_sh (I) : Shadows (Tree.sq g (Tree.mom P I)) (Tree.sq G (Tree.mom Q I)) :=
  have m : Shadows (Tree.mom P I) (Tree.mom Q I) := .sum fun i _ => hp.apply i
  Shade.dot m (Shade.mv (Shade.inverse hg (s.metric.ne_sh (Shade.det hg))) m)

theorem hard : Tree.Hard G Q all minor :=
  fun _ hI m n => (s.mass hI m n).ne_sh (sq_sh s hg hp _)

omit hg in
theorem gauge_sh {I} (h : I ⊆ all) (m : I ∈ minor) (n : 2 ≤ I.card) :
    Shadows (gauge P I) (gauge Q I) := by
  have u : Shadows (Tree.mom P I) (Tree.mom Q I) := .sum fun i _ => hp.apply i
  apply Shadows.pi
  intro i
  rw [Resonance.gauge, Resonance.gauge, Pi.single_apply, Pi.single_apply]
  split
  · exact (u.apply 1).inv ((s.gauge_denominator h m n).ne_sh (u.apply 1))
  · exact .zero

theorem action_sh [Tree.Theory] (hh : Shadows H L) :
    Shadows (partialAction g P H) (partialAction G Q L) := by
  have d := Shade.det hg
  have v := d.inv (s.metric.ne_sh d)
  have r : Tree.Across (Tree.pointRel Shade.rel) all
      (fun _ => g) (fun _ => G) (fun _ => P) (fun _ => Q) :=
    ⟨hg.entry, v, v.mul d, fun i _ => (hp.apply i).apply⟩
  exact (r.acrossBuild (D := minor) (h := fun _ => H) (h' := fun _ => L)
    (v := fun _ => gauge P) (v' := fun _ => gauge Q)
    (fun i _ => (hh.apply i).entry)
    (fun I h m n => (sq_sh s hg hp I).inv (hard s hg hp I h m n))
    (fun _ h m n => (gauge_sh s hp h m n).apply)).action

end Negative

namespace Negative

def extra {R : Type} [Zero R] (u : Quire N → R) : Leaf N → R
  | some i => u i
  | none => 0

variable {p : Plane} {w : Shape K N} {e : Event K N}
variable {G : Tree.M ℂ} {P : Quire N → Tree.V ℂ} {H : Quire N → Tree.M ℂ}
variable (h : Frame.Snapshot p w e G P H)
include h

theorem inputs : Tree.Inputs G (extra P) (extra H) all where
  metric := h.inputs.metric
  symm
    | none, hi => (none_notMem_all hi).elim
    | some i, _ => h.inputs.symm i (Finset.mem_univ _)
  symbol
    | none, hi => (none_notMem_all hi).elim
    | some i, _ => h.inputs.symbol i (Finset.mem_univ _)

theorem transfer [Tree.Theory] (s : Soundboard (cloth p e) (momenta p w e)) :
    Shadows (tap p w e) (Tree.amp G P H Finset.univ) := by
  have hp : Shadows (momenta p w e) (extra P) := .pi (by rintro (_|i); exact .zero; exact h.mom i)
  have hh : Shadows (polar p w e) (extra H) := .pi (by rintro (_|i); exact .zero; exact h.pol i)
  have c : Tree.mom (extra P) all = 0 := by
    rw [Tree.mom, all, Finset.sum_map]; exact h.conserve
  have a : partialAction G (extra P) (extra H) = Tree.amp G P H Finset.univ := by
    rw [partialAction_eq_amp (inputs h) c (hard s h.g hp)]
    exact (Tree.treeFacts ..).embed_amp Function.Embedding.some (fun _ _ => rfl) (fun _ _ => rfl)
  rw [← a]
  exact action_sh s h.g hp hh

end Negative

variable {p : Plane} {t : ℝ} {w : Shape K N} {W : Shape ℝ N} {e : Event K N} {E : Event ℝ N}

/-- Good locus for evaluating a note. -/
structure Focus (p : Plane) (w : Shape K N) (e : Event K N) : Prop where
  limited : Limited w
  charge (i : Quire N) : Plane.Appreciable (w i).q
  hit : p.dome.Hit w e
  station : Station p w e
  board : Soundboard (cloth p e) (momenta p w e)
  tap_limited : Limited (tap p w e)

namespace Landmark

variable [Stencil] [PlaneTheory] [ArcTheory] [ElemTheory] [IntegrationTheory] [GenericTheory]
variable [Tree.Theory]

/-- The tap is limited at hits near a landmark; appreciable
if the landmark is a target. -/
theorem measure (f : Landmark p t W E) (hw : Shadows w W) (he : Shadows e E)
    (hit : p.dome.Hit w e) :
    Focus p w e ∧ (Target p.model W E → Bright (tap p w e)) := by
  obtain ⟨_, _, _, h, g⟩ := Frame.snapshot f hw he
  have facts := f.toSheet.facts hw
  have s : Soundboard (cloth p e) (momenta p w e) :=
    { metric := ⟨_, Shade.det h.g, h.inputs.metric.isUnit_det.ne_zero⟩
      mass i m n := mass_hit facts i m n hit
      gauge_denominator i m n :=
        Resonance.charge facts i m (Finset.card_pos.mp (by omega)) _ }
  have v := Negative.transfer h s
  exact ⟨⟨hw.limited, fun i => ⟨_, (hw.apply i).fst.fst, f.arranged.charge i⟩,
    hit, f.station hw he, s, v.limited⟩, fun target => ⟨_, v, g target⟩⟩

theorem focus (f : Landmark p t W E) (hw : Shadows w W) : Focus p w (recall p W E w) :=
  (f.measure hw (f.recall_sh hw) (f.recall_hit hw)).1

theorem audible (f : Landmark p t W E) (hw : Shadows w W)
    (target : Target p.model W E) : Bright (tap p w (recall p W E w)) :=
  (f.measure hw (f.recall_sh hw) (f.recall_hit hw)).2 target

end Landmark

/-! ## Regularity of the minority action -/

namespace Lento

variable {A R : Type} [Reps A R] [AddCommGroup A] [Prices A] [Arcs A]
variable {D : Set A}

def rel (t : ℝ) (D : Set A) : EE.Rel (A → KC) (A → KC) where
  r _ _ := Lento t D
  mono h _ := h
  add := Lento.add
  neg := Lento.neg
  mul := Lento.mul
  zero := .const .zero
  one := .const .one
  half := by
    have h : (EE.half : A → KC) = fun _ => (2 : KC)⁻¹ := by
      funext x
      simp [EE.half]
    rw [h]
    exact .const (((Shadows.ofNat 2).inv (by norm_num)).price)

variable {g : A → KM} {P : A → Leaf N → Tree.V KC}

theorem det (hg : Lento t D g) : Lento t D (fun x => (g x).det) :=
  (rel t D).det_pi (g := 0) (p := 0) hg.entry

theorem inverse [ArcTheory] (hg : Lento t D g) (hd : ∀ x ∈ D, Low 0 (g x).det) :
    Lento t D (fun x => (g x)⁻¹) := by
  have adj : Lento t D (fun x => (g x).adjugate) :=
    .matrix ((rel t D).adjugate_pi (g := 0) (p := 0) hg.entry)
  simp only [Matrix.inv_def, Ring.inverse_eq_inv]
  exact .matrix fun i j => (hg.det.inv hd).mul (adj.entry i j)

theorem mom (hp : Lento t D P) (I) : Lento t D (fun x => Tree.mom (P x) I) := by
  simp only [Tree.mom, ← Finset.sum_attach I]
  exact sum (I := ↥I) (fun i => hp.apply i)

variable [ArcTheory]

theorem doGauge (hp : Lento t D P) {I} (h : ∀ x ∈ D, Low 0 (Tree.mom (P x) I 1)) :
    Lento t D (fun x => gauge (P x) I) := by
  refine .pi fun i => ?_
  simp only [Resonance.gauge, Pi.single_apply]
  split
  · exact ((hp.mom I).apply 1).inv h
  · exact .const .zero

theorem doSquare (hp : Lento t D P) (hg : Lento t D g)
    (hd : ∀ x ∈ D, Low 0 (g x).det) (I) :
    Lento t D (fun x => Tree.sq (g x) (Tree.mom (P x) I)) :=
  let h := (hp.mom I).apply
  sum (fun i => (h i).mul (sum fun j => ((hg.inverse hd).entry i j).mul (h j)))

theorem doPartial [Tree.Theory] {H : A → Leaf N → KM}
    (hg : Lento t D g) (hp : Lento t D P) (hh : Lento t D H)
    (s : ∀ x ∈ D, Soundboard (g x) (P x)) :
    Lento t D (fun x => partialAction (g x) (P x) (H x)) := by
  have hd x hx := (s x hx).metric.exactPrice.low
  have di := hg.det.inv hd
  have r : Tree.Across (rel t D) all g g P P :=
    ⟨hg.entry, di, di.mul hg.det, fun i _ => (hp.apply i).apply⟩
  have hu : Tree.AcrossHard (rel t D) all g g P P minor := fun I i m n =>
    (hp.doSquare hg hd I).inv (fun x hx => ((s x hx).mass i m n).exactPrice.low)
  let v x := Resonance.gauge (P x)
  have hv : Tree.AcrossGauge (rel t D) all v v minor := fun _ i m n =>
    (hp.doGauge (fun x hx => ((s x hx).gauge_denominator i m n).exactPrice.low)).apply
  exact (r.acrossBuild (h := H) (h' := H) (fun i _ => (hh.apply i).entry) hu hv).action

variable {w : A → Shape K N} {e : A → Event K N}
variable [IntegrationTheory] [PlaneTheory] (hg : p.Valid t)
include hg

theorem doMetric {u : A → K4} (hu : Lento t D u) :
    Lento t D (fun x => p.metric (u x)) := by
  have z : Lento t D (fun _ => (0:K)) := .const .zero
  have l : Lento t D (fun _ => (1:K)) := .const .one
  have s := hu.apply 3
  have x := hu.apply 2
  have b := (s.viaB hg).mul x
  exact vec4 (vec4 ((s.viaA hg).pow 2) z z b)
    (vec4 z z z l) (vec4 z z l z) (vec4 b l z ((s.viaC hg).mul (x.pow 2)))

theorem doCloth (he : Lento t D e) : Lento t D (fun x => cloth p (e x)) :=
  .matrix fun i j => (((he.doPoint.doSlice hg).doMetric hg).entry i j).ofK

variable [FilterTheory] [TransferTheory]

theorem doMomenta (hw : Lento t D w) (he : Lento t D e) :
    Lento t D (fun x => momenta p (w x) (e x)) := by
  refine .pi ?_
  rintro (_|i)
  · exact .const .zero
  · exact .pi fun j =>
      (((hw.apply i).doMomentum hg he.doPoint (he.speed i)).apply j).ofK

theorem doOptic (hw : Lento t D w) (he : Lento t D e) :
    Lento t D (fun x => polar p (w x) (e x)) := by
  refine .pi ?_
  rintro (_|i)
  · exact .const .zero
  · exact (hw.apply i).doPolar hg he.doPoint (he.speed i)

theorem doTap [Tree.Theory] (hw : Lento t D w) (he : Lento t D e)
    (h : ∀ x ∈ D, Focus p (w x) (e x)) :
    Lento t D (fun x => tap p (w x) (e x)) :=
  (he.doCloth hg).doPartial (hw.doMomenta hg he) (hw.doOptic hg he)
    (fun x hx => (h x hx).board)

end Lento

namespace Resonance

variable {x y : KC}

theorem Bright.mul (hx : Bright x) (hy : Bright y) : Bright (x*y) :=
  let ⟨_, h, n⟩ := hx
  let ⟨_, g, m⟩ := hy
  ⟨_, h.mul g, mul_ne_zero n m⟩

theorem Bright.inv (hx : Bright x) : Bright x⁻¹ :=
  let ⟨_, h, n⟩ := hx
  ⟨_, h.inv n, inv_ne_zero n⟩

theorem Bright.div (hx : Bright x) (hy : Bright y) : Bright (x/y) :=
  div_eq_mul_inv x y ▸ hx.mul hy.inv

theorem Bright.one : Bright 1 := ⟨_, .one, one_ne_zero⟩

theorem Bright.prod {J : Type} {f : J → KC} (h : ∀ j, Bright (f j)) (s : Finset J) :
    Bright (∏ j ∈ s, f j) := by
  classical
  induction s using Finset.induction with
  | empty => rw [Finset.prod_empty]; exact one
  | insert i s hi ih => rw [Finset.prod_insert hi]; exact (h i).mul ih

theorem Bright.of_abs (h : Plane.Appreciable x.abs) : Bright x := by
  obtain ⟨_, h, n⟩ := h
  obtain ⟨_, hx⟩ := limited_norm_iff.mp h.limited
  rw [h.uniq hx.norm] at n
  exact ⟨_, hx, norm_ne_zero_iff.mp n⟩

theorem Bright.phase (u) : Bright (KC.phase u) := by
  apply of_abs
  rw [KC.abs_phase]
  exact ⟨_, .one, one_ne_zero⟩

theorem appreciable_abs {u : K} (h : Plane.Appreciable u) : Plane.Appreciable |u| :=
  let ⟨_, g, n⟩ := h
  ⟨_, g.abs, abs_ne_zero.mpr n⟩

theorem appreciable_sqrt {u : K} (h : Plane.Appreciable u) (hu : 0 ≤ u) :
    Plane.Appreciable u.sqrt :=
  let ⟨_, g, n⟩ := h
  ⟨_, g.sqrt, (Real.sqrt_pos.mpr (lt_of_le_of_ne (g.nonneg hu) n.symm)).ne'⟩

/-! ## The amplitude -/

def head (p : Plane) (w : Shape K N) (e : Event K N) : KC :=
  ((p.A e.s * p.ρ e.s : K) : KC) *
    tap p w e *
    ∏ i, crumb p (w i) (point e) (e.V i)

def bell (p : Plane) (w : Shape K N) (e : Event K N) : KC :=
  fresnelZ (Matrix.toLin' (second p w e))

/-- The amplitude in a note. Does not include the Maslov
phase — that oscillation goes in the carrier. -/
def timbre (p : Plane) (w : Shape K N) (e : Event K N) : KC :=
  head p w e * bell p w e

end Resonance

namespace Focus

variable (f : Focus p w e)

include f in
theorem bell_unit [OscTheory] : Bright (bell p w e) := by
  apply Bright.of_abs
  apply appreciable_sqrt _ (KC.normSq_nonneg _)
  rw [bell, normSq_fresnelZ f.station.morse, LinearMap.det_toLin']
  exact (appreciable_abs f.station.det).inv

variable [PlaneTheory] (hp : p.Valid t)
include hp

theorem scalar_unit : Bright (((p.A e.s * p.ρ e.s : K) : KC)) :=
  .ofK ((hp.bounds.A_unit _).mul (hp.bounds.ρ_unit _))

include f

theorem crumb_unit (i) : Bright (crumb p (w i) (point e) (e.V i)) := by
  rw [crumb]
  refine (Bright.phase _).div (.ofK (appreciable_sqrt ?_ ?_))
  · have a : Plane.Appreciable 2 := ⟨_, .ofNat _, by norm_num⟩
    exact (((a.mul (appreciable_abs (f.charge i))).mul (hp.bounds.A_unit _)).mul
      (hp.bounds.ρ_unit _)).mul (appreciable_abs (f.station.unit i))
  · exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num)
      (abs_nonneg _)) (hp.A_pos _).le) (hp.ρ_pos _).le) (abs_nonneg _)

variable [OscTheory]

theorem timbre_limited : Limited (timbre p w e) :=
  (((scalar_unit hp).limited.mul f.tap_limited).mul (Bright.prod (f.crumb_unit hp) _).limited).mul
    f.bell_unit.limited

theorem timbre_sounds (h : Bright (tap p w e)) : Bright (timbre p w e) :=
  (((scalar_unit hp).mul h).mul (.prod (f.crumb_unit hp) _)).mul f.bell_unit

end Focus

theorem price_mul_diff {x y u v : KC} {q}
    (hx : Price 0 x) (hv : Price 0 v) (d : Price q (x-y)) (e : Price q (u-v)) :
    Price q (x*u - y*v) := by
  rw [← sub_add_sub_cancel _ (x*v), ← mul_sub, ← sub_mul]
  apply Price.add
  · simpa only [zero_add] using hx.mul e
  · simpa only [add_zero] using d.mul hv

theorem Lento.prod {A R : Type} [Reps A R] [AddCommGroup A] [Prices A] [Arcs A]
    {D : Set A} {J : Type} {f : J → A → KC} (h : ∀ j, Lento t D (f j)) (s : Finset J) :
    Lento t D (fun x => ∏ j ∈ s, f j x) := by
  classical
  induction s using Finset.induction with
  | empty =>
    simp only [Finset.prod_empty]
    exact .const .one
  | insert i s hi ih => simpa only [Finset.prod_insert hi] using (h i).mul ih

namespace Focus

theorem fresnel_lifts [OscTheory] {A R : Type} [Reps A R] {D : Set A}
    {m : A → Square} (h : LiftsOn m D) :
    LiftsOn (fun x => fresnelZ (Matrix.toLin' (m x))) D :=
  liftsOn_fresnelZ (fun z => h.mulVec (.const z))

theorem fresnel_lips [OscTheory] {x y : Square}
    (hx : MorseZ (Matrix.toLin' x)) (hy : MorseZ (Matrix.toLin' y))
    {q} (h : Price q (x-y)) :
    Price q (fresnelZ (Matrix.toLin' x) - fresnelZ (Matrix.toLin' y)) := by
  refine price_sub_fresnelZ hx hy fun z hz => ?_
  rw [Matrix.toLin'_apply, Matrix.toLin'_apply, ← Matrix.sub_mulVec]
  simpa only [add_zero] using h.mulVec hz

def locus (p : Plane) (N : ℕ) : Set (Shape K N × Event K N) :=
  {x | Focus p x.1 x.2}

theorem root : Lento t (locus p N) (fun x => x) := by
  refine .id (fun x (h : Focus p x.1 x.2) => ?_)
  exact h.limited.price.pair h.station.limited.price

theorem unit {x} (h : x ∈ locus p N) (i) : Low 0 (x.2.V i) :=
  ((show Focus p x.1 x.2 from h).station.unit i).exactPrice.low

theorem weight {x} (h : x ∈ locus p N) (i) : Low 0 (x.1 i).q :=
  ((show Focus p x.1 x.2 from h).charge i).exactPrice.low

variable [ArcTheory] [IntegrationTheory] [PlaneTheory] [TransferTheory] [FilterTheory]
variable (hp : p.Valid t)
include hp

theorem second_lento : Lento t (locus p N) (fun x => second p x.1 x.2) :=
  root.fst.doSecond hp root.snd (fun _ => unit)

variable [Tree.Theory] [ElemTheory]

theorem head_lento : Lento t (locus p N) (fun x => head p x.1 x.2) := by
  have h := root (t := t) (p := p) (N := N)
  have s := h.snd.time
  exact ((((s.viaA hp).mul (s.rho hp)).ofK).mul
    (h.fst.doTap hp h.snd (fun _ hx => hx))).mul
    (.prod (fun i => (h.fst.apply i).doCrumb hp h.snd.doPoint (h.snd.speed i)
      (fun _ hx => weight hx i) (fun _ hx => unit hx i)) _)

variable [OscTheory]

theorem timbre_lifts : LiftsOn (fun x => timbre p x.1 x.2) (locus p N) :=
  (head_lento hp).lifts.mul (fresnel_lifts (second_lento hp).lifts)

theorem timbre_lips {v : Shape K N} {d : Event K N} (f : Focus p w e) (g : Focus p v d)
    {q} (hw : Price q (w-v)) (he : Price q (e-d)) :
    Price q (timbre p w e - timbre p v d) := by
  have hx : (w, e) ∈ locus p N := f
  have hy : (v, d) ∈ locus p N := g
  have a := head_lento hp (N := N)
  have ph := a.price hx
  have pl := a.lips hx hy (hw.pair he)
  have sl := (second_lento hp).lips hx hy (hw.pair he)
  dsimp only at ph pl sl
  exact price_mul_diff (u := bell p w e) ph g.bell_unit.exactPrice.price pl
    (fresnel_lips f.station.morse g.station.morse sl)

end Focus

end

section

open ZoomCalc Beam Hits Resonance

variable [Zoom] {N : ℕ}

theorem phase_sum {J : Type} (s : Finset J) (f : J → K) :
    KC.phase (∑ i ∈ s, f i) = ∏ i ∈ s, KC.phase (f i) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert i s hi ih => rw [Finset.sum_insert hi, KC.phase_add, ih, Finset.prod_insert hi]

theorem ratio_sign {x : K} {X} (hx : Shadows x X) (h : X ≠ 0) :
    x / |x| = sgn (decide (0 < X)) := by
  rcases lt_or_gt_of_ne h with h|h
  · have g := hx.lt_zero h
    rw [abs_of_neg g, decide_eq_false h.not_gt, div_neg, div_self g.ne]; rfl
  · have g := hx.pos h
    rw [abs_of_pos g, decide_eq_true h, div_self g.ne']; rfl

variable [Request] [Design] [Forecast]

/-- Carrier angle. -/
def resonance (s : Stage) (b : Score N) (e : Event K N) : K :=
  s.n * value s.toPlane (b.shape s) e +
    ∑ j, maslov (b.shape s j) (b j).level (e.V j)

theorem note_eq (s : Stage) (b : Score N) (e) :
    note s b e = timbre s.toPlane (b.shape s) e * KC.phase (resonance s b e) := by
  simp only [note, scone_eq, Finset.prod_mul_distrib, timbre, head, bell, resonance,
    KC.phase_add, phase_sum]
  ac_rfl

variable [Stencil]

/-- Fix the album of a score. This also plays any score
with the same shape shadow. -/
structure Player (s : Stage) (N : ℕ) (c : K)
    extends Album s.toPlane (s.fy s.geom) N c where
  valid : s.Valid

variable {s : Stage} {c : K}

namespace Player

variable (a : Player s N c)

def Tuned (b : Score N) : Prop := Shadows (b.shape s) a.W

theorem exists_of_plays [StencilLaw] [SeedTheory] {b : Score N}
    (hs : s.Valid) (h : b.Plays s c) : ∃ a : Player s N c, a.Tuned b := by
  obtain ⟨_, _, temp, sh, c, cut⟩ := h.exists_shadows
  exact ⟨⟨⟨_, Sheet.mk' hs.frame.plane temp, _, c, cut⟩, hs⟩, sh⟩

def track (b : Score N) (i : a.Index) :=
  note s b (a.mark (b.shape s) i)

def loud (b : Score N) (i : a.Index) :=
  timbre s.toPlane (b.shape s) (a.mark (b.shape s) i)

def bit (i : a.Index) (j : Quire N) : K :=
  sgn (decide (0 < (a.W j).q)) * sgn (Landmark.sh_branch i.pt j)

def offset (b : Score N) (i : a.Index) : K :=
  ∑ j, -(a.bit i j * (K.pi * (b j).level / 2))

def carrier (b : Score N) (i : a.Index) : K :=
  s.n * Landmark.critical s.toPlane a.W i.pt (b.shape s) + a.offset b i

def tint (R : Response) (w : Shape K N) (i : a.Index) :=
  strike R w (a.mark w i)

variable {b d : Score N} {q : ℝ}

theorem offset_lips (i : a.Index) (h : Price q (b-d)) :
    Price q (a.offset b i - a.offset d i) := by
  rw [offset, offset, ← Finset.sum_sub_distrib]
  refine Price.sum (fun j _ => ?_)
  have hl : Price q ((b j).level - (d j).level) := (h.apply j).snd.snd
  have p (v) : Price 0 (sgn v) := by cases v; exact Price.one.neg; exact .one
  have bp : Price 0 (a.bit i j) := (p _).mul (p _) |>.mono (by simp)
  have low := (Shadows.ofNat (A := K) 2).low (by norm_num)
  rw [neg_sub_neg, ← mul_sub, ← sub_div, ← mul_sub]
  simpa only [zero_add, sub_zero] using bp.mul ((Price.pi_const.mul hl.sub_symm).div low)

theorem tune (hb : a.Tuned b) (hq : 0 < q) (h : Price q (d.shape s - b.shape s)) :
    a.Tuned d := shadows_carry hb (h.high hq)

variable [PlaneTheory] [ArcTheory] [ElemTheory] [IntegrationTheory] [GenericTheory]

theorem angle_eq (hb : a.Tuned b) (i : a.Index) :
    resonance s b (a.mark (b.shape s) i) = a.carrier b i := by
  change Shadows (b.shape s) a.W at hb
  rw [resonance, carrier, (a.event i).critical_eq hb]
  refine congrArg (_ + ·) (Finset.sum_congr rfl fun j _ => ?_)
  have h : branch ((a.mark (b.shape s) i).V j) = Landmark.sh_branch i.pt j :=
    congrFun ((a.event i).recall_branch hb) _
  rw [maslov, bit, h, ratio_sign (hb.apply j).fst.fst (a.sheet.arranged.charge j)]

theorem track_eq (hb : a.Tuned b) (i : a.Index) :
    a.track b i = a.loud b i * KC.phase (a.carrier b i) := by
  rw [track, note_eq, a.angle_eq hb]; rfl

theorem carrier_lips (hb : a.Tuned b) (hd : a.Tuned d)
    (h : Price (s.ny 2) (b-d)) (sh : Price (s.ny 2) (b.shape s - d.shape s)) (i : a.Index) :
    Price (s.ny 1) (a.carrier b i - a.carrier d i) := by
  rw [carrier, carrier, add_sub_add_comm, ← mul_sub]
  apply Price.add
  · have g := (n_price s).price.mul ((a.event i).critical_lento.lips hb hd sh)
    rwa [← ny_add, show (-1:ℝ)+2 = 1 by norm_num] at g
  · exact (a.offset_lips i h).mono ((ny_mono s).monotone (by norm_num))

theorem mark_lips {u v : Shape K N} (hu : Shadows u a.W) (hv : Shadows v a.W)
    (g : Price q (u-v)) (i : a.Index) :
    Price q (a.mark u i - a.mark v i) :=
  (a.event i).recall_slow.lips hu hv g

/-! ### Readout -/

theorem sum_catalog (hb : a.Tuned b) (f : Event K N → KC) :
    ∑ e ∈ catalog s.toPlane (b.shape s) c, f e = ∑ i, f (a.mark (b.shape s) i) := by
  symm
  refine Finset.sum_bij (fun i _ => a.mark (b.shape s) i) ?_
    (fun _ _ _ _ h => a.inj hb h) ?_ (fun _ _ => rfl)
  · exact fun i _ => (a.window hb).mem.mpr (a.mem hb i)
  · intro e he
    rw [(a.window hb).mem, ← a.range_eq hb] at he
    exact let ⟨_, h⟩ := he; ⟨_, Finset.mem_univ _, h⟩

attribute [local instance] chimeByHits

theorem sum_ping (hb : a.Tuned b) :
    ping s b c = ∑ i, a.track b i :=
  a.sum_catalog hb (note s b)

theorem sum_echo (hb : a.Tuned b) (R : Response) :
    echo s R b c = ∑ i, a.track b i * a.tint R (b.shape s) i :=
  a.sum_catalog hb (fun e => note s b e * strike R (b.shape s) e)

variable [Tree.Theory]

theorem focus (hb : a.Tuned b) (i : a.Index) :
    Focus s.toPlane (b.shape s) (a.mark (b.shape s) i) :=
  (a.event i).focus hb

theorem focus_of_mem (hb : a.Tuned b) {e} (he : e ∈ events s.toPlane (b.shape s) c) :
    Focus s.toPlane (b.shape s) e := by
  rw [← a.range_eq hb] at he
  obtain ⟨_, rfl⟩ := he
  exact a.focus hb _

variable [OscTheory]

theorem loud_limited (hb : a.Tuned b) (i) : Limited (a.loud b i) :=
  (a.focus hb i).timbre_limited a.sheet.hp

theorem track_limited (hb : a.Tuned b) (i) : Limited (a.track b i) := by
  rw [a.track_eq hb]
  exact (a.loud_limited hb i).mul (Bright.phase _).limited

theorem loud_target (hb : a.Tuned b) {i : a.Index} (target : Target s.model a.W i.pt) :
    Bright (a.loud b i) :=
  (a.focus hb i).timbre_sounds a.sheet.hp ((a.event i).audible hb target)

theorem track_target (hb : a.Tuned b) {i : a.Index} (target : Target s.model a.W i.pt) :
    Bright (a.track b i) := by
  rw [a.track_eq hb]
  exact (a.loud_target hb target).mul (.phase _)

variable [TransferTheory] [FilterTheory]

theorem loud_lips (hb : a.Tuned b) (hd : a.Tuned d)
    (h : Price q (b.shape s - d.shape s)) (i : a.Index) :
    Price q (a.loud b i - a.loud d i) :=
  (a.focus hb i).timbre_lips a.sheet.hp (a.focus hd i) h (a.mark_lips hb hd h i)

theorem track_lips (hb : a.Tuned b) (hd : a.Tuned d)
    (h : Price (s.ny 2) (b-d)) (sh : Price (s.ny 2) (b.shape s - d.shape s)) (i : a.Index) :
    Price (s.ny 1) (a.track b i - a.track d i) := by
  rw [a.track_eq hb, a.track_eq hd]
  exact price_mul_diff (a.loud_limited hb i).price (Price.phase _)
    ((a.loud_lips hb hd sh i).mono ((ny_mono s).monotone (by norm_num)))
    ((a.carrier_lips hb hd h sh i).phase_sub)

end Player
/-! ## Ray responses -/

namespace Player

variable (a : Player s N c)
variable {R S : Response} {w v : Shape K N} {b d : Score N} {q : ℝ}

def slot (w : Shape K N) (i : a.Index) (j : Quire N) :=
  ((a.mark w i).1, (w j).y, (a.mark w i).V j)

theorem tint_eq (i : a.Index) :
    a.tint R w i = ∑ j, (w j).q • R (a.slot w i j) := rfl

variable [PlaneTheory] [ArcTheory] [ElemTheory] [IntegrationTheory] [GenericTheory]

theorem slot_limited (hw : Shadows w a.W) (i j) : Limited (a.slot w i j) :=
  have h := a.shadow hw i
  (h.fst.pair ((hw.apply j).fst.snd.fst.pair (h.snd.apply j))).limited

theorem slot_diff (hw : Shadows w a.W) (hv : Shadows v a.W) (g : Price q (w-v)) (i j) :
    Price q (a.slot w i j - a.slot v i j) :=
  have h := a.mark_lips hw hv g i
  h.fst.pair ((g.apply j).fst.snd.fst.pair (h.snd.apply j))

theorem tint_price (hw : Shadows w a.W) (h : Gentle s R) (i) :
    Price (s.ny (-0.0001)) (a.tint R w i) := by
  rw [tint_eq]
  refine .sum fun j _ => ?_
  simpa only [zero_add] using
    (hw.apply j).fst.fst.price.smul (h.price _ (a.slot_limited hw i j))

theorem tint_ray (hw : Shadows w a.W) (h : ∀ x, Limited x → Price q (R x - S x)) (i) :
    Price q (a.tint R w i - a.tint S w i) := by
  rw [tint_eq, tint_eq, ← Finset.sum_sub_distrib]
  refine .sum fun j _ => ?_
  rw [← smul_sub]
  simpa only [zero_add] using (hw.apply j).fst.fst.price.smul (h _ (a.slot_limited hw i j))

theorem tint_lips (hw : Shadows w a.W) (hv : Shadows v a.W) (h : Gentle s R)
    (g : Price (s.ny q) (w-v)) {m : ℝ} (hq : 0.0001 < q) (hm : m ≤ q - 0.0002) (i) :
    Price (s.ny m) (a.tint R w i - a.tint R v i) := by
  rw [tint_eq, tint_eq, ← Finset.sum_sub_distrib]
  refine .sum fun j _ => ?_
  obtain ⟨_, hv'⟩ := a.slot_limited hv i j
  rw [← sub_add_sub_cancel _ ((w j).q • R (a.slot v i j)), ← smul_sub, ← sub_smul]
  apply Price.add
  · have d := a.slot_diff hw hv g i j
    have p := (h.hol _ hv'.limited).price_sub_disc (fun _ hy =>
      h.price _ (thick_monad.disc (ny_pos s (by norm_num : (0:ℝ) < 0.0001)).le _ hv' hy
        |> Shadows.limited)) (d.high (ny_mono s hq)) mem_disc_self d
    refine ((hw.apply j).fst.fst.price.smul p).mono ?_
    rw [zero_add, ← ny_add, ← ny_sub]
    exact (ny_mono s).monotone (by linarith only [hm])
  · refine ((g.apply j).fst.fst.smul (h.price _ hv'.limited)).mono ?_
    rw [← ny_add]
    exact (ny_mono s).monotone (by linarith only [hm])

attribute [local instance] chimeByHits

variable [Tree.Theory] [OscTheory]

theorem echo_price (hb : a.Tuned b) (h : Gentle s R) :
    Price (s.ny (-0.0001)) (echo s R b c) := by
  rw [a.sum_echo hb]
  refine .sum fun i _ => ?_
  simpa only [zero_add] using (a.track_limited hb i).price.mul (a.tint_price hb h i)

theorem echo_close_ray (hb : a.Tuned b) (h : ∀ x, Limited x → Price q (R x - S x)) :
    Price q (echo s R b c - echo s S b c) := by
  rw [a.sum_echo hb, a.sum_echo hb, ← Finset.sum_sub_distrib]
  refine .sum fun i _ => ?_
  rw [← mul_sub]
  simpa only [zero_add] using (a.track_limited hb i).price.mul (a.tint_ray hb h i)

theorem ping_limited (hb : a.Tuned b) : Limited (ping s b c) := by
  rw [a.sum_ping hb]
  choose x hx using a.track_limited hb
  exact (Shadows.sum fun i _ => hx i).limited

theorem limited (hb : a.Tuned b) {e} (he : e ∈ catalog s.toPlane (b.shape s) c) :
    Limited e ∧ Limited (tap s.toPlane (b.shape s) e) ∧ Limited (note s b e) := by
  rw [(a.window hb).mem, ← a.range_eq hb] at he
  obtain ⟨i, rfl⟩ := he
  exact ⟨(a.shadow hb i).limited, (a.focus hb i).tap_limited, a.track_limited hb i⟩

variable [StencilLaw] [TransferTheory] [FilterTheory]

theorem close (hb : a.Tuned b) (pd : d.Playable s) (g : Price (s.ny 2) (b-d)) :
    Price (s.ny 0.1) (ping s b c - ping s d c) ∧
    ∀ R, Gentle s R → Price (s.ny 0.1) (echo s R b c - echo s R d c) := by
  have n : 0 < s.ny 2 := ny_pos s (by norm_num)
  have sh := pd.shape_lip a.valid n g
  have hd := a.tune hb n sh.sub_symm
  have l := a.track_lips hb hd g sh
  constructor
  · rw [a.sum_ping hb, a.sum_ping hd, ← Finset.sum_sub_distrib]
    exact .sum fun i _ => (l i).mono ((ny_mono s).monotone (by norm_num))
  intro R h
  rw [a.sum_echo hb, a.sum_echo hd, ← Finset.sum_sub_distrib]
  refine .sum fun i _ => ?_
  rw [← sub_add_sub_cancel _ (a.track b i * a.tint R (d.shape s) i), ← mul_sub, ← sub_mul]
  apply Price.add
  · have u := a.tint_lips hb hd h sh (m := 0.1) (by norm_num) (by norm_num) i
    simpa only [zero_add] using (a.track_limited hb i).price.mul u
  · refine ((l i).mul (a.tint_price hd h i)).mono ?_
    rw [← ny_add]
    exact (ny_mono s).monotone (by norm_num)

end Player
end

section

open ZoomCalc
attribute [local instance] chimeByHits

public section

theorem resonanceTheory [Request] [Design] [Forecast]
    [Stencil] [StencilLaw] [SeedTheory] [PlaneTheory] [ArcTheory] [ElemTheory]
    [IntegrationTheory] [GenericTheory] [Tree.Theory] [OscTheory] :
    Resonance where
  sum_ping _ _ _ _ := rfl
  sum_echo _ _ _ _ _ := rfl
  limited hs ha _ he :=
    let ⟨a, h⟩ := Player.exists_of_plays hs ha
    a.limited h he
  echo_close_ray hs ha g :=
    let ⟨a, h⟩ := Player.exists_of_plays hs ha
    a.echo_close_ray h g

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.J.Det.resonanceTheory
end

end

/-! ## Chirp law

Vary the principal levels by a vector on the square-root scale.
After scaling, this has a shadow; the square-root-scaled action
variation also has a shadow (`ravel`). So the mixed phase
difference result yields a law for the phase increments up to
shadows. The mixed Maslov difference vanishes exactly.

In particular, although we needn't know a phase increment beyond
its unit modulus, we understand the coupling between increments at
two variations and their sum. This is what will allow a simultaneous
noncancellation argument.

We keep a general variable set J and a wiring of the five legs to
these variables, not necessarily injective yet.
-/

section

open ZoomCalc Beam Resonance

variable [Request] [Design] [Forecast] [Zoom] {N : ℕ} {J : Type}

/-- Variation in level and shadow at the square-root scale. -/
def Sweep (s : Stage) (u : J → K) (x : J → ℝ) : Prop :=
  ∀ j, Shadows (u j / s.n.sqrt) (x j)

variable {s : Stage} {u v : J → K} {x y : J → ℝ}

theorem sqrt_price (s : Stage) : ExactPrice (s.ny (-0.5)) s.n.sqrt := by
  rw [show s.ny (-0.5) = s.ny (-1)/2 by unfold Params.ny Params.fy; ring]
  exact (n_price s).sqrt (n_pos s).le

theorem Sweep.add (h : Sweep s u x) (g : Sweep s v y) : Sweep s (u+v) (x+y) := by
  intro j
  rw [Pi.add_apply, add_div]
  exact (h j).add (g j)

/-- Wire the principal legs to variables for the chirp. -/
def playShift (b : Score N) (k : Fin 5 → J) (u : J → K) : Score N :=
  b.chirp (u ∘ k)

namespace Player

variable (b : Score N) (k : Fin 5 → J)

/-- Levels added. -/
def shove (k : Fin 5 → J) (u : J → K) : Quire N → K
  | .inl j => u (k j)
  | .inr _ => 0

/-- Resulting action displacement. -/
def motion (u : J → K) (j : Quire N) : K :=
  shove k u j / |(b j).q|

section
omit [Request] [Design] [Forecast]

theorem level_shift (j) : (playShift b k u j).level = (b j).level + shove k u j := by
  cases j
  · rfl
  · exact (add_zero _).symm

theorem shove_add (j : Quire N) :
    shove k (u+v) j = shove k u j + shove k v j := by
  cases j
  · rfl
  · exact (add_zero _).symm

theorem motion_add : motion b k (u+v) = motion b k u + motion b k v := by
  funext j
  simp [motion, shove_add, add_div]

end

theorem shape_shift :
    (playShift b k u).shape s = Landmark.alter (b.shape s) (motion b k u) := by
  funext j
  have e : (playShift b k u j).1 = (b j).1 := by
    cases j
    · exact add_zero _
    · rfl
  have spin : (playShift b k u j).spin = (b j).spin := by
    cases j
    · exact add_zero _
    · rfl
  simp only [Score.shape, asLeg, Reed.q, Reed.B, Landmark.alter, Leg.I,
    level_shift, e, spin, motion]
  rw [add_right_comm _ (shove k u j), add_div _ (shove k u j)]

theorem scale_motion (j) :
    s.n.sqrt * motion b k u j = (shove k u j / s.n.sqrt) / |(b.shape s j).q| := by
  rw [motion, show (b.shape s j).q = (b j).q / s.n from rfl,
    abs_div, abs_of_pos (n_pos s), div_div_div_comm, div_div_eq_mul_div,
    mul_comm _ s.n, eq_div_iff (sqrt_price s).ne_zero,
    mul_right_comm, ← sq, K.sq_sqrt (n_pos s).le]

variable [Stencil] {c : K} (a : Player s N c)
variable {b k}

theorem motion_sh (h : a.Tuned b) (hu : Sweep s u x) :
    Shadows (s.n.sqrt • motion b k u) (a.ravel k x) := by
  refine .pi fun j => ?_
  rw [Pi.smul_apply, smul_eq_mul, scale_motion]
  change Shadows (b.shape s) a.W at h
  cases j with
  | inl j =>
    exact (hu _).div (h.apply _).fst.fst.abs
      (abs_ne_zero.mpr (a.sheet.arranged.charge _))
  | inr j =>
    rw [shove, zero_div, zero_div]
    exact .zero

theorem motion_price (h : a.Tuned b) (hu : Sweep s u x) :
    Price (s.ny 0.5) (motion b k u) := by
  have g := (sqrt_price s).inv.price.smul (a.motion_sh (k := k) h hu).price
  rwa [add_zero, ← ny_neg, neg_neg, inv_smul_smul₀ (sqrt_price s).ne_zero] at g

theorem shape_price (h : a.Tuned b) (hu : Sweep s u x) :
    Price (s.ny 0.5) ((playShift b k u).shape s - b.shape s) := by
  rw [shape_shift]
  intro j
  have g := (a.motion_price (k := k) h hu).apply j
  change Price _ (((b.shape s j).1, (b.shape s j).2 + _) - (b.shape s j))
  apply price_prod_iff.mpr
  simpa only [Prod.fst_sub, sub_self, Prod.snd_sub, add_sub_cancel_left] using
    And.intro Price.zero g

theorem tuned_shift (h : a.Tuned b) (hu : Sweep s u x) : a.Tuned (playShift b k u) :=
  a.tune h (ny_pos s (by norm_num : (0:ℝ) < 0.5)) (a.shape_price h hu)

theorem offset_add (b) (i) :
    a.offset (playShift b k (u+v)) i - a.offset (playShift b k u) i =
      a.offset (playShift b k v) i - a.offset b i := by
  simp only [offset, ← Finset.sum_sub_distrib, level_shift, shove_add, mul_add, add_div]
  exact Finset.sum_congr rfl fun j _ => by abel

variable [PlaneTheory] [ArcTheory] [ElemTheory] [IntegrationTheory] [GenericTheory]

theorem twist_sh (h : a.Tuned b) (hu : Sweep s u x) (hv : Sweep s v y) (i : a.Index) :
    Shadows
      ((a.carrier (playShift b k (u+v)) i - a.carrier (playShift b k u) i)
        - (a.carrier (playShift b k v) i - a.carrier b i))
      (a.twist k i x y) := by
  simp only [carrier, shape_shift, motion_add, Album.twist_eq]
  rw [add_sub_add_comm, offset_add, add_sub_add_comm _ (a.offset (playShift b k v) i),
    add_sub_add_right_eq_sub, ← mul_sub, ← mul_sub, ← mul_sub]
  have ps := ny_pos s (by norm_num : (0:ℝ) < 0.5)
  have g := (a.event i).mixed_sh h ((a.motion_price (k := k) h hu).high ps).shadows
    ((a.motion_price (k := k) h hv).high ps).shadows (a.motion_sh h hu) (a.motion_sh h hv)
  simpa only [K.sq_sqrt (n_pos s).le] using g

def wind (b : Score N) (k : Fin 5 → J) (i : a.Index) (u : J → K) : K :=
  a.carrier (playShift b k u) i - a.carrier b i

theorem beats (h : a.Tuned b) (hu : Sweep s u x) (hv : Sweep s v y) (i : a.Index) :
    Shadows (a.wind b k i (u+v) - a.wind b k i u - a.wind b k i v) (a.twist k i x y) := by
  rw [wind, wind, wind, sub_sub_sub_cancel_right]
  exact a.twist_sh h hu hv i

variable [Tree.Theory] [OscTheory] [TransferTheory] [FilterTheory]

/-- On the variation range, replace each track by its fixed initial
value times the phase increment. -/
theorem shift_track (h : a.Tuned b) (hu : Sweep s u x) (i : a.Index) :
    Price (s.ny 0.5)
      (a.track (playShift b k u) i - a.track b i * KC.phase (a.wind b k i u)) := by
  have h' := a.tuned_shift (k := k) h hu
  rw [a.track_eq h', a.track_eq h, mul_assoc, wind, ← KC.phase_add, add_sub_cancel,
    ← sub_mul]
  simpa only [add_zero] using
    (a.loud_lips h' h (a.shape_price h hu) i).mul (Price.phase _)

theorem shift_ping (h : a.Tuned b) (hu : Sweep s u x) :
    letI := chimeByHits
    Price (s.ny 0.5)
      (ping s (playShift b k u) c - ∑ i, a.track b i * KC.phase (a.wind b k i u)) := by
  let := chimeByHits
  rw [a.sum_ping (a.tuned_shift h hu), ← Finset.sum_sub_distrib]
  exact Price.sum (fun i _ => a.shift_track h hu i)

end Player
end

section
open Set ZoomCalc
variable [Zoom] {N : ℕ}

/-! ### A pair of mixed cells detects a line -/

namespace Album

omit [Zoom] in
theorem cells {l m : Line} (h : l ≠ m) {x y} (ne : x ≠ y) :
    l.cell x ∉ range m.cell ∨ l.cell y ∉ range m.cell := by
  by_contra! g
  obtain ⟨⟨_, hx⟩, _, hy⟩ := g
  cases show _ = x from congrArg Prod.fst hx
  cases show _ = y from congrArg Prod.fst hy
  exact h (Line.unique ne hx hy).symm

variable {p : Plane} {t : ℝ} [Stencil] {c : Line → K} (a : ∀ l, Album p t N (c l))

/-- In Latin readout we form products across all ten lines. Their
chirp forms are sums, and still distinguish the contributing
event-tuples. -/
theorem latin_twist :
    Function.Injective (fun i : ∀ l, (a l).Index => ∑ l, (a l).twist l.cell (i l)) := by
  intro i j h
  funext l
  by_contra ne
  obtain ⟨x, y, r, s, hxy, g⟩ := (a l).twist_ne _ l.injective ne
  let X : Cell → ℝ := Pi.single (l.cell x) r
  let Y : Cell → ℝ := Pi.single (l.cell y) s
  have aux (d : ∀ m, (a m).Index) :
      (∑ m, (a m).twist m.cell (d m)) X Y = (a l).twist l.cell (d l) X Y := by
    rw [LinearMap.sum_apply, LinearMap.sum_apply, Finset.sum_eq_single_of_mem l (Finset.mem_univ _)]
    intro m _ neq
    rw [twist_eq]
    rcases cells neq.symm hxy with h₀|h₀
    · rw [(a m).single_zero m.cell h₀, zero_dotProduct]
    · rw [(a m).single_zero m.cell h₀, Matrix.mulVec_zero, dotProduct_zero]
  apply g
  dsimp only at h
  rw [← aux i, ← aux j, h]

end Album

end

/-!
## Chirp masks

A mask is a finite phase sum where

* the coefficients are fixed across sweeps,
* the phases have the bilinear shadow law for increments,
* the bilinear forms distinguish summands within a mask.

We will say a mask is *heard* at a sweep when the value
recovers, in price, even the loudest contributing coefficient.
The key result later finds a sweep where all of finitely many masks
are heard.

Here we produce two types of mask. The first is for a single score,
to sound its ping. The second clears an alternating sum of ten
ratios. Here we distribute over all tuples of events. Coefficients
in the mask include the alternating sum of the tints (ray responses)
at that tuple; they can involve severe cancellation or be exactly zero.
We freeze even these coefficients; price stability of the approximation
is good enough to use the "heard" property.
-/

section

open ZoomCalc Beam Resonance

attribute [local instance] chimeByHits

variable [Request] [Design] [Forecast] [Zoom] {J : Type}

/-- A mask, possibly with zero coefficients. -/
structure Mask (s : Stage) (J : Type) where
  I : Type
  [fintype : Fintype I]
  [nonempty : Nonempty I]
  coef : I → KC
  form : I → Album.ChirpForm J
  distinguish : Function.Injective form
  angle : I → (J → K) → K
  mixed {u v x y} : Sweep s u x → Sweep s v y → ∀ i,
    Shadows (angle i (u+v) - angle i u - angle i v) (form i x y)

attribute [instance] Mask.fintype Mask.nonempty

namespace Mask

variable {s : Stage} (m : Mask s J)

def signal (u : J → K) : KC := ∑ i, m.coef i * KC.phase (m.angle i u)

def Heard (u : J → K) : Prop :=
  ∀ q, Price q (m.signal u) → ∀ i, Price q (m.coef i)

theorem Heard.low {m : Mask s J} {u} (h : m.Heard u) {i} {q}
    (hi : Low q (m.coef i)) : Low q (m.signal u) :=
  fun ⟨_, p, g⟩ => hi ⟨_, p, h _ g i⟩

end Mask

variable {N : ℕ}

namespace Clear

section
omit [Zoom] [Request] [Design] [Forecast]

variable {R : Type} [Field R] {I : Line → Type} [∀ l, Fintype (I l)]
variable (f g : ∀ l, I l → R)

/-- Clear an expected value to a weighted sum over tuples. -/
theorem one_line (l) (hp : ∑ i, f l i ≠ 0) :
    (∏ m, ∑ i, f m i) * ((∑ i, f l i * g l i) / (∑ i, f l i)) =
      ∑ i : ∀ m, I m, (∏ m, f m (i m)) * g l (i l) := by
  let h m j := f m j * (if m = l then g m j else 1)
  calc
    _ = ∏ m, ∑ i, h m i := by
      rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ l),
        mul_assoc, mul_div_cancel₀ _ hp]
      conv_rhs => rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ l)]
      congr 1
      · refine Finset.prod_congr rfl fun m hm => ?_
        simp [h, (Finset.mem_erase.mp hm).1]
      · simp [h]
    _ = _ := by
      rw [Fintype.prod_sum]
      refine Finset.sum_congr rfl fun _ _ => ?_
      simp only [h, Finset.prod_mul_distrib]
      simp

theorem clear (p e : Line → R)
    (hp : ∀ l, p l = ∑ i, f l i) (he : ∀ l, e l = ∑ i, f l i * g l i)
    (nz : ∀ l, p l ≠ 0) :
    (∏ l, p l) * alternating (fun l => e l / p l) =
      ∑ i : ∀ l, I l, (∏ l, f l (i l)) * alternating (fun l => g l (i l)) := by
  simp only [← alternating_mul, ← alternating_sum]
  congr 1
  funext l
  simp only [hp, he]
  exact one_line f g l (hp l ▸ nz l)

end

section
omit [Request] [Design] [Forecast]

theorem price_prod {f : J → KC} (h : ∀ i, Price 0 (f i)) (s : Finset J) :
    Price 0 (∏ i ∈ s, f i) := by
  simpa using Price.prod (s := s) (fun i _ => h i)

theorem price_diff_prod {f g : J → KC} {q} (hf : ∀ i, Price 0 (f i)) (hg : ∀ i, Price 0 (g i))
    (h : ∀ i, Price q (f i - g i)) (s : Finset J) :
    Price q ((∏ i ∈ s, f i) - (∏ i ∈ s, g i)) := by
  classical
  induction s using Finset.induction with
  | empty => rw [Finset.prod_empty, Finset.prod_empty, sub_self]; exact .zero
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi]
    exact price_mul_diff (hf i) (price_prod hg _) (h i) ih

end

/-- Approximate a single product times alternating sum in the cleared
expression, replacing each track by a phase-modulated fixed track,
and freezing the tint. -/
theorem error (s : Stage) {f g f₀ g₀ : Line → KC} {φ : Line → K}
    (pf : ∀ l, Price 0 (f l))
    (pg : ∀ l, Price (s.ny (-0.0001)) (g l))
    (hf : ∀ l, Price (s.ny 0.5) (f l - f₀ l * KC.phase (φ l)))
    (hg : ∀ l, Price (s.ny 0.02) (g l - g₀ l)) :
    Price (s.ny 0.02) ((∏ l, f l) * alternating g -
      ((∏ l, f₀ l) * alternating g₀) * KC.phase (∑ l, φ l)) := by
  let k l := f₀ l * KC.phase (φ l)
  have pk (l) : Price 0 (k l) :=
    price_carry (pf l) ((hf l).sub_symm.mono (ny_pos s (by norm_num)).le)
  rw [mul_right_comm (∏ l, f₀ l), phase_sum, ← Finset.prod_mul_distrib]
  rw [← sub_add_sub_cancel _ ((∏ l, k l) * alternating g), ← sub_mul, ← mul_sub]
  apply Price.add
  · refine ((price_diff_prod pf pk hf _).mul (price_alternating pg)).mono ?_
    rw [← ny_add]
    exact (ny_mono s).monotone (by norm_num)
  · rw [← alternating_sub]
    simpa only [zero_add] using (price_prod pk Finset.univ).mul (price_alternating hg)

end Clear

variable [Stencil] {s : Stage} [PlaneTheory]

namespace Player

variable {c : K} (a : Player s N c) {b : Score N} {k : Fin 5 → J}

theorem nonempty : Nonempty a.toAlbum.Index :=
  let ⟨i, _⟩ := a.target
  ⟨i⟩

variable [ArcTheory] [ElemTheory] [IntegrationTheory] [GenericTheory]

def mask (hb : a.Tuned b) (hk : Function.Injective k) : Mask s J where
  I := a.Index
  nonempty := a.nonempty
  coef := a.track b
  form := a.twist k
  distinguish := a.twist_injective k hk
  angle := a.wind b k
  mixed := a.beats hb

theorem mask_heard [OscTheory] [Tree.Theory] [TransferTheory] [FilterTheory]
    (hb : a.Tuned b) (hk : Function.Injective k)
    {u x} (hu : Sweep s u x) (h : (a.mask hb hk).Heard u) :
    Low 0 (ping s (playShift b k u) c) := by
  obtain ⟨i, g⟩ := a.target
  have p := h.low (i := i) (a.track_target hb g).exactPrice.low
  exact low_carry p ((a.shift_ping hb hu).high (ny_pos s (by norm_num)))

/-- A hit near a score can be represented; in particular,
targeted hits correspond to targeted indices. -/
theorem represent (hb : a.Tuned b) {w : Shape K N} {e}
    (hw : Price (s.ny 0.1) (b.shape s - w)) (he : s.dome.Hit w e)
    (target : ∃ W E, Target s.model W E ∧ Shadows w W ∧ Shadows e E)
    (arc : e.s ∈ Set.Ioo c (c + 2*K.pi)) :
    ∃ i, a.mark w i = e ∧ Target s.model a.W i.pt := by
  have sh := close_sh' (show Shadows (b.shape s) a.W from hb)
    (hw.high (ny_pos s (by norm_num))).shadows
  obtain ⟨i, h⟩ : e ∈ Set.range (a.mark w) := by rw [a.range_eq sh]; exact ⟨he, arc⟩
  obtain ⟨W, E, t, g, f⟩ := target
  refine ⟨i, h, ?_⟩
  rw [← h] at f
  rwa [g.uniq sh, f.uniq (a.shadow sh i)] at t

end Player

namespace Clef

variable [ArcTheory] [ElemTheory] [IntegrationTheory] [GenericTheory]
variable {c : Line → K} (a : ∀ l, Player s N (c l)) {b : Line → Score N}

def mask (hb : ∀ l, (a l).Tuned (b l)) (R : Response) (w : Line → Shape K N) :
    Mask s Cell where
  I := ∀ l, (a l).Index
  nonempty := ⟨fun l => Classical.choice (a l).nonempty⟩
  coef i := (∏ l, (a l).track (b l) (i l)) *
    alternating (fun l => (a l).tint R (w l) (i l))
  form i := ∑ l, (a l).twist l.cell (i l)
  distinguish := Album.latin_twist (fun l => (a l).toAlbum)
  angle i u := ∑ l, (a l).wind (b l) l.cell (i l) u
  mixed hu hv i := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib,
      LinearMap.sum_apply, LinearMap.sum_apply]
    exact .sum fun l _ => (a l).beats (hb l) hu hv (i l)

/-- Cleared expression before freezing tracks and tints. -/
def term (R : Response) (d : Line → Score N) (i : ∀ l, (a l).Index) : KC :=
  (∏ l, (a l).track (d l) (i l)) * alternating (fun l => (a l).tint R ((d l).shape s) (i l))

variable {R : Response} {d : Line → Score N} {w : Line → Shape K N}

theorem sum_eq (hd : ∀ l, (a l).Tuned (d l)) (nz : ∀ l, ping s (d l) (c l) ≠ 0) :
    ∑ i, term a R d i = (∏ l, ping s (d l) (c l)) *
      alternating (fun l => ratio s R (d l) (c l)) :=
  (Clear.clear (fun l => (a l).track (d l)) (fun l => (a l).tint R ((d l).shape s))
    _ (fun l => echo s R (d l) (c l))
    (fun l => (a l).sum_ping (hd l)) (fun l => (a l).sum_echo (hd l) R) nz).symm

def play (b : Line → Score N) (u : Cell → K) (l : Line) : Score N :=
  playShift (b l) l.cell u

variable [OscTheory] [Tree.Theory]
variable (hb : ∀ l, (a l).Tuned (b l))

/-- Recover tint price at a targeted tuple by cancelling fixed tracks. -/
theorem unpack {i : ∀ l, (a l).Index}
    (target : ∀ l, Target s.model (a l).W (i l).pt)
    {q} (h : Price q ((mask a hb R w).coef i)) :
    Price q (alternating (fun l => (a l).tint R (w l) (i l))) := by
  change Price q ((∏ l, (a l).track (b l) (i l)) * _) at h
  have g := Bright.prod (fun l => (a l).track_target (hb l) (target l)) Finset.univ
  have k := g.inv.exactPrice.price.mul h
  rwa [zero_add, inv_mul_cancel_left₀ g.ne] at k

variable [TransferTheory] [FilterTheory]
variable (hR : Gentle s R) (hw : ∀ l, Price (s.ny 0.1) ((b l).shape s - w l))
variable {u : Cell → K} {x} (hu : Sweep s u x)
include hb hR hw hu

theorem error :
    Price (s.ny 0.02)
      ((∑ i, term a R (play b u) i) - (mask a hb R w).signal u) := by
  let d := play b u
  have hd (l) : (a l).Tuned (d l) := (a l).tuned_shift (hb l) hu
  have close (l) : Price (s.ny 0.1) ((d l).shape s - w l) := by
    rw [← sub_add_sub_cancel _ ((b l).shape s)]
    exact (((a l).shape_price (hb l) hu).mono ((ny_mono s).monotone (by norm_num))).add (hw l)
  have sh (l) : Shadows (w l) (a l).W :=
    close_sh' (hd l) ((close l).high (ny_pos s (by norm_num))).shadows
  dsimp only [Mask.signal, mask, term]
  rw [← Finset.sum_sub_distrib]
  exact Price.sum fun i _ => Clear.error s
    (fun l => ((a l).track_limited (hd l) (i l)).price)
    (fun l => (a l).tint_price (hd l) hR (i l))
    (fun l => (a l).shift_track (k := l.cell) (hb l) hu (i l))
    (fun l => (a l).tint_lips (hd l) (sh l) hR (close l) (by norm_num) (by norm_num) (i l))

/-- Read responses at targeted tuples from the ratio bound,
provided the mask is heard. -/
theorem readout
    (heard : (mask a hb R w).Heard u)
    (nz : ∀ l, Low 0 (ping s (play b u l) (c l)))
    (bound : Price (s.ny 0.02) (alternating (fun l => ratio s R (play b u l) (c l))))
    {e : Line → Event K N}
    (hit : ∀ l, s.dome.Hit (w l) (e l))
    (target : ∀ l, ∃ W E, Target s.model W E ∧ Shadows (w l) W ∧ Shadows (e l) E)
    (arc : ∀ l, (e l).s ∈ Set.Ioo (c l) (c l + 2*K.pi)) :
    Price (s.ny 0.02) (alternating (fun l => strike R (w l) (e l))) := by
  have hd (l) : (a l).Tuned (play b u l) := (a l).tuned_shift (hb l) hu
  have ps : Price (s.ny 0.02) ((mask a hb R w).signal u) := by
    refine price_carry ?_ (error a hb hR hw hu).sub_symm
    rw [sum_eq a hd (fun l => (nz l).ne_zero)]
    simpa only [zero_add] using
      (Clear.price_prod (fun l => ((a l).ping_limited (hd l)).price) Finset.univ).mul bound
  choose i he ht using fun l =>
    (a l).represent (hb l) (hw l) (hit l) (target l) (arc l)
  simpa only [Player.tint, he] using unpack a hb ht (heard _ ps i)

end Clef

end

/-!
# Sounding the chimes

* Detection and liftability of the finite but moving (and not
  a priori uniformly bounded) phase sum.
* Finding a sweep where all masks are heard.
* Sounding and Latin readout; provider of `ChimeLaw`.

See ADS jfabric ("Sampling on a level cube", "Recovering the
test from the measurements"), `Chimes` for the interface, and the
first part of this file for estimates on the measurements and the two mask
constructions.
-/

section
namespace Finder

open Ultra ZoomCalc Set

/-!
## Finite root sums

Here we assemble a general tool for lifting finite sums. Think of
the events as roots of a system with properness and isolation
properties. Root count is detectable, in both directions.

As to summing, we needn't choose individual roots consistently
with liftability. We only need a witness (tuple listing all roots)
per parameter, satisfying a closed condition; the sum is independent
of the witness.
-/

variable {A R B S : Type} [Reps A R] [Reps B S]
variable {U : Set A} {V : Set B} {P : A × B → Prop}

/-- Descent via compactly constrained witnesses. Choose at the
raw level so as to avoid detected failure. -/
theorem lift_via [Nonempty S] (cv : CompactZ V)
    (closed : DetectOn (U ×ˢ V) fun z => ¬ P z)
    (cover : ∀ a ∈ U, ∃ b ∈ V, P (a, b))
    {C T : Type} [Reps C T] {f : A → C}
    (pull : LiftsOn (fun z => f z.1) {z ∈ U ×ˢ V | P z}) :
    LiftsOn f U := by
  obtain ⟨v, hv⟩ := cv
  obtain ⟨d, hd, m⟩ := closed.tests_mono
  let test : Hy (R → ℕ → S → Prop) := fun x n y => y ∈ v ∧ ¬ d n (x, y)
  let pick : Hy (R → S) := fun x => Render.pick UIdx.index (test x)
  refine ⟨fun x => pull.model (x, pick x), fun a ha x hx => ?_⟩
  have hp (n) : Ev (test x n (pick x)) := by
    refine Render.pick_ev (P := test x) (fun n => ev_index (n+1)) (fun k => ?_) n
    obtain ⟨b, hb, p⟩ := cover a ha
    obtain ⟨y, v', hy⟩ := hv.complete hb
    have h : Ev (¬ d k (x, y)) :=
      ev_not.mpr fun e => (hd ⟨ha, hb⟩ (hx.pair hy)).mpr ⟨_, e⟩ p
    exact (v'.and h).mono fun g => ⟨_, fun _ l => ⟨g.1, fun e => g.2 (m _ l e)⟩⟩
  obtain ⟨b, hb, r⟩ := hv.sound (hp 0).left
  refine pull.models ⟨⟨ha, hb⟩, ?_⟩ (hx.pair r)
  by_contra h
  obtain ⟨n, e⟩ := (hd ⟨ha, hb⟩ (hx.pair r)).mp h
  exact ev_not.mp (hp n).right e

theorem detect_exists (cv : CompactZ V) (h : DetectOn (U ×ˢ V) P) :
    DetectOn U fun a => ∃ b ∈ V, P (a, b) := by
  obtain ⟨_, g⟩ := cv
  exact h.exists_compact _ (fun _ => g.sound) fun _ hb =>
    let ⟨_, hy, r⟩ := g.complete hb
    ⟨_, r, hy⟩

theorem detect_forall (cv : CompactZ V) (h : DetectOn (U ×ˢ V) P) :
    DetectOn U fun a => ∀ b ∈ V, P (a, b) := by
  obtain ⟨_, g⟩ := cv
  exact h.forall_compact _ (fun _ => g.sound) fun _ hb =>
    let ⟨_, hy, r⟩ := g.complete hb
    ⟨_, r, hy⟩

/-- Root family with an approximate-root test. To specify
separation, supply a "close" equivalence relation (e.g. agreement
of shadows) and a detectable smaller relation (e.g. positive price
of the difference). -/
structure Protected (U : Set A) (root : A → Finset B) (V : Set B)
    (close near : B → B → Prop) (test : A × B → Prop) : Prop where
  compact : CompactZ V
  contains {a b} : a ∈ U → b ∈ root a → b ∈ V
  closed : DetectOn (U ×ˢ V) fun z => z.2 ∉ root z.1
  equiv : Equivalence close
  unique {a b c} : a ∈ U → b ∈ root a → c ∈ root a → close b c → b = c
  apart : DetectOn (V ×ˢ V) fun z => ¬ close z.1 z.2
  proximity : DetectOn (V ×ˢ V) fun z => near z.1 z.2
  inner {b c} : near b c → close b c
  self (b) : near b b
  check : DetectOn (U ×ˢ V) test
  checks {a b} : a ∈ U → b ∈ root a → test (a, b)
  recover {a b} : a ∈ U → test (a, b) → ∃ c ∈ root a, close b c

namespace Protected

variable {root : A → Finset B} {close near : B → B → Prop} {test : A × B → Prop}
variable (h : Protected U root V close near test)

def tuples (V : Set B) (n : ℕ) := {b : Fin n → B | ∀ i, b i ∈ V}

def Perfect (root : A → Finset B) (n : ℕ) (z : A × (Fin n → B)) : Prop :=
  (∀ i, z.2 i ∈ root z.1) ∧ Function.Injective z.2

section
omit [Reps A R] [Reps B S]

variable {n : ℕ} {a : A} {b : Fin n → B}

theorem Perfect.le (g : Perfect root n (a, b)) : n ≤ (root a).card := by
  simpa using Finset.card_le_card_of_injOn (s := Finset.univ) (t := root a)
    b (fun i _ => g.1 i) g.2.injOn

theorem Perfect.sum {M : Type} [AddCommMonoid M] (g : Perfect root n (a, b))
    (k : (root a).card = n) (f : B → M) :
    ∑ i, f (b i) = ∑ x ∈ root a, f x := by
  classical
  have e : Finset.univ.image b = root a := by
    refine Finset.eq_of_subset_of_card_le (Finset.image_subset_iff.mpr (fun i _ => g.1 i)) ?_
    rw [Finset.card_image_of_injective _ g.2, k]
    simp
  rw [← e, Finset.sum_image g.2.injOn]

end

abbrev Pairs (n : ℕ) := {p : Fin n × Fin n // p.1 ≠ p.2}

include h

theorem cover {a} (ha : a ∈ U) {n} (k : n ≤ (root a).card) :
    ∃ b ∈ tuples V n, Perfect root n (a, b) := by
  obtain ⟨e⟩ : Nonempty (Fin n ↪ ↥(root a)) :=
    Function.Embedding.nonempty_of_card_le (by simpa)
  exact ⟨_, fun i => h.contains ha (e i).2,
    fun i => (e i).2, Subtype.val_injective.comp e.injective⟩

/-- Imperfections can be detected: either not all roots,
or proximity between two entries. -/
theorem imperfect (n : ℕ) :
    DetectOn (U ×ˢ tuples V n) (fun z => ¬ Perfect root n z) := by
  have g : DetectOn (U ×ˢ tuples V n) (fun z => (∃ i, z.2 i ∉ root z.1) ∨
      ∃ p : Pairs n, near (z.2 p.val.1) (z.2 p.val.2)) :=
    .or (.exists_countable fun i => h.closed.comp
      (.pair (.fst .id) (.apply (.snd .id) i)) (fun _ hz => ⟨hz.1, hz.2 _⟩))
      (.exists_countable fun p => h.proximity.comp
        (.pair (.apply (.snd .id) p.val.1) (.apply (.snd .id) p.val.2))
        (fun _ hz => ⟨hz.2 _, hz.2 _⟩))
  refine g.congr fun z hz => ⟨?_, ?_⟩
  · rintro (⟨i, g⟩|⟨p, g⟩) r
    · exact g (r.1 i)
    · exact p.2 (r.2 (h.unique hz.1 (r.1 _) (r.1 _) (h.inner g)))
  · intro g
    by_contra! e
    refine g ⟨e.1, fun i j k => ?_⟩
    by_contra ne
    have c : near (z.2 i) (z.2 j) := k ▸ h.self _
    exact e.2 ⟨(i, j), ne⟩ c

variable [GenericTheory]

theorem compact_tuples (n) : CompactZ (tuples V n) := CompactZ.pi (fun _ => h.compact)

theorem count_lt (n : ℕ) : DetectOn U (fun a => (root a).card < n) := by
  refine (detect_forall (h.compact_tuples n) (h.imperfect n)).congr fun a ha => ⟨?_, ?_⟩
  · intro g
    by_contra! k
    obtain ⟨_, b, r⟩ := h.cover ha k
    exact g _ b r
  · exact fun k _ _ r => k.not_ge r.le

/-- Count from below by approximate, separated tuples. -/
theorem count_ge (n : ℕ) : DetectOn U (fun a => n ≤ (root a).card) := by
  have g : DetectOn (U ×ˢ tuples V n) (fun z => (∀ i, test (z.1, z.2 i)) ∧
      ∀ p : Pairs n, ¬ close (z.2 p.val.1) (z.2 p.val.2)) :=
    .and (.forall_finite fun i => h.check.comp
      (.pair (.fst .id) (.apply (.snd .id) i)) (fun _ hz => ⟨hz.1, hz.2 _⟩))
      (.forall_finite fun p => h.apart.comp
        (.pair (.apply (.snd .id) p.val.1) (.apply (.snd .id) p.val.2))
        (fun _ hz => ⟨hz.2 _, hz.2 _⟩))
  refine (detect_exists (h.compact_tuples n) g).congr fun a ha => ⟨?_, ?_⟩
  · rintro ⟨b, -, p, s⟩
    choose e he ce using fun i => h.recover ha (p i)
    refine Perfect.le (b := e) ⟨he, fun i j (k : e i = e j) => ?_⟩
    by_contra ne
    exact s ⟨(i, j), ne⟩ (h.equiv.trans (k ▸ ce i) (h.equiv.symm (ce j)))
  · intro k
    obtain ⟨b, v, r⟩ := h.cover ha k
    exact ⟨b, v, fun i => h.checks ha (r.1 i), fun p c =>
      p.2 (r.2 (h.unique ha (r.1 _) (r.1 _) c))⟩

theorem count (n : ℕ) : DetectOn U (fun a => (root a).card = n) :=
  ((h.count_lt (n+1)).and (h.count_ge n)).congr fun _ _ => by omega

variable [Nonempty S]
variable {C T : Type} [Reps C T] [AddCommGroup C] [AddCommGroup T] [RepsGroup C T]

/-- A liftable summand on a protected family gives a liftable sum. -/
theorem sum {f : A × B → C} (hf : LiftsOn f {z | z.1 ∈ U ∧ z.2 ∈ root z.1}) :
    LiftsOn (fun a => ∑ b ∈ root a, f (a, b)) U := by
  refine .glue _ h.count (fun _ _ => ⟨_, rfl⟩) fun n => ?_
  refine lift_via (h.compact_tuples n)
    ((h.imperfect n).mono (fun _ hz => ⟨hz.1.1, hz.2⟩))
    (fun _ ha => h.cover ha.1 ha.2.ge) ?_
  refine LiftsOn.congr ?_ (fun z hz => Perfect.sum hz.2 hz.1.1.2 (fun b => f (z.1, b)))
  exact .sum fun i _ => hf.comp (.pair (.fst .id) (.apply (.snd .id) i))
    (fun _ hz => ⟨hz.1.1.1, hz.2.1 i⟩)

end Protected

open Filter Topology

/-- Non-shadowing is detectable, directly by countably many
raw tests. -/
theorem apart [TopologicalSpace S] [FirstCountableTopology S] [ShadowReps B S]
    {f : A → B} (h : LiftsOn f U) (s : S) :
    DetectOn U fun a => ¬ Shadows (f a) s := by
  obtain ⟨v, g⟩ := exists_antitone_basis (𝓝 s)
  refine ⟨fun n x => h.model x ∉ v n, fun _ ha _ hx => ?_⟩
  dsimp only
  rw [(h.models ha hx).shadows_iff, g.toHasBasis.tendsto_right_iff, not_forall]
  simp only [true_implies, ev_not]
  rfl

theorem equiv [AddCommGroup B] [TopologicalSpace S] [AddCommGroup S] [RepsGroup B S]
    [IsTopologicalAddGroup S] [ShadowReps B S] :
    Equivalence fun x y : B => Shadows (x-y) 0 where
  refl x := by rw [sub_self]; exact .zero
  symm h := by simpa using h.neg
  trans h g := by simpa using h.add g

end Finder
end

/-!
## Applying the tool to events

The residuals are the oval equations and gradient coefficients in
event variables. Take the circuit as a closed interval in the exact
test, open interval in the approximate test. Thus these tests are
closed and open respectively; thanks to the clean cuts exact events
pass both.

Separation means different shadows. Approximate roots (open test)
can always be projected to genuine ones with the same shadow.
-/

section

open Set ZoomCalc Beam Hits

namespace Tracker

variable [Zoom] {N : ℕ}

/-- Residual system on events (exact equations of a hit). -/
def defect (p : Plane) (w : Shape K N) (e : Event K N) : Screen × (Quire N → K) :=
  (coeff p w e, fun i => e.V i^2 - p.dome.rad (w i) e.X e.s)

theorem defect_zero {p : Plane} {w : Shape K N} {e} :
    defect p w e = 0 ↔ p.dome.Hit w e := by
  rw [defect, Prod.mk_eq_zero]
  refine ⟨?_, fun h => ⟨coeff_zero h, funext fun i => sub_eq_zero.mpr (h.oval i)⟩⟩
  rintro ⟨g, h⟩
  exact ⟨fun i => sub_eq_zero.mp (congrFun h i),
    congrFun g 0, neg_eq_zero.mp (congrFun g 1)⟩

variable {p : Plane} {t : ℝ}

theorem defect_lifts [PlaneTheory] (hp : p.Valid t)
    {A R : Type} [Reps A R] {U : Set A} {w : A → Shape K N} {e : A → Event K N}
    (hw : LiftsOn w U) (he : LiftsOn e U) :
    LiftsOn (fun x => defect p (w x) (e x)) U := by
  have hd := he.fst.snd.post hp.calculus.d.lifts
  have hD := he.fst.snd.post hp.calculus.D_uniform.lifts
  have hE := he.fst.snd.post hp.calculus.E.lifts
  have y i := (hw.apply i).fst.snd.fst
  refine .pair (.pi ?_) (.pi fun i => ?_)
  · intro k
    fin_cases k
    · exact .sum (s := Finset.univ) fun i _ => ((hw.apply i).fst.fst).mul (he.snd.apply i)
    · refine .neg (.sum fun i _ => ((hw.apply i).fst.fst).mul ?_)
      have r := ((y i).pow 2).div (.const 2) (fun _ _ => by norm_num)
      exact ((hw.apply i).snd.add ((hD.mul (y i)).mul (he.snd.apply i))).add
        (r.mul (((hD.pow 2).add hE).sub (hd.pow 2)))
  · exact ((he.snd.apply i).pow 2).sub
      (.sub (.mul (.const 2) (hw.apply i).snd) ((he.fst.fst.sub (hd.mul (y i))).pow 2))

/-- A compact search space containing all limited events. -/
theorem space [GenericTheory] (N : ℕ) :
    ∃ V : Set (Event K N), CompactZ V ∧ ∀ e, Limited e → e ∈ V := by
  let I := Icc (-(mon (-1))) (mon (-1))
  have c : CompactZ I :=
    let ⟨_, s, t⟩ := rep_Icc _ _
    ⟨_, fun h => s _ h, fun h => let ⟨_, r, g⟩ := t _ h; ⟨_, g, r⟩⟩
  have b {x : K} (h : Price 0 x) : x ∈ I :=
    abs_le.mp (h.high (by norm_num : (-1:ℝ)<0)).abs_lt_mon.le
  refine ⟨_, CompactZ.prod (CompactZ.prod c c) (CompactZ.pi fun _ => c), fun _ h => ?_⟩
  exact ⟨⟨b h.price.fst.fst, b h.price.fst.snd⟩, fun i => b (h.price.snd.apply i)⟩

/-- Approximate-root test. -/
def test (p : Plane) (w : Shape K N) (c : K) (e : Event K N) : Prop :=
  High 0 (defect p w e) ∧ e.s ∈ Ioo c (c+2*K.pi)

variable {w : Shape K N} {c : K} {e : Event K N}

theorem checks (f : Hits.Window p w c) (he : e ∈ catalog p w c) : test p w c e := by
  obtain ⟨hit, g⟩ := f.mem.mp he
  rw [test, defect_zero.mpr hit]
  exact ⟨.zero, g⟩

theorem miss (f : Hits.Window p w c) :
    e ∉ catalog p w c ↔
      defect p w e ≠ 0 ∨ e.s < c ∨ c+2*K.pi < e.s := by
  rw [not_iff_comm, f.mem]
  simp only [not_or, not_lt, not_ne_iff, defect_zero]
  exact ⟨fun ⟨h, g⟩ => f.clean h g (by rw [sub_self]; exact .zero),
    fun h => ⟨h.1, Ioo_subset_Icc_self h.2⟩⟩

variable [Stencil] [PlaneTheory] [ArcTheory] [ElemTheory] [IntegrationTheory] [GenericTheory]

theorem recover (a : Album p t N c) (hw : Shadows w a.W) (h : test p w c e) :
    ∃ b ∈ catalog p w c, Shadows (e-b) 0 := by
  have d := h.1.shadows
  have ov : Shade.OnOvals p w e := d.snd.apply
  have arc := Ioo_subset_Icc_self h.2
  obtain ⟨E, he⟩ := Shade.limited a.sheet.hp hw
    (a.sh.limited.squeeze a.upper.limited arc.1 arc.2) ov
  have f := a.sheet.at_hit (Shade.hit_of_coeff a.sheet.hp hw he ov d.fst)
  have gap := f.in_open a.cut ⟨a.sh.le he.fst.snd arc.1, he.fst.snd.le a.upper arc.2⟩
  let i : a.Index := ⟨_, f.hit, gap⟩
  exact ⟨_, (a.window hw).mem.mpr (a.mem hw i), close_sh he (a.shadow hw i)⟩

section

variable {A R : Type} [Reps A R] {U : Set A} {w : A → Shape K N} {c : A → K}

theorem protected_family (hp : p.Valid t) (hw : LiftsOn w U) (hc : LiftsOn c U)
    (album : ∀ x ∈ U, ∃ a : Album p t N (c x), Shadows (w x) a.W) :
    ∃ V, Finder.Protected U (fun x => catalog p (w x) (c x)) V
      (fun e b => Shadows (e-b) 0) (fun e b => High 0 (e-b))
      (fun z => test p (w z.1) (c z.1) z.2) := by
  obtain ⟨V, cv, v⟩ := space N
  have hd : LiftsOn (fun z => defect p (w z.1) z.2) (U ×ˢ V) :=
    defect_lifts hp (hw.comp (.fst .id) (fun _ h => h.1)) (.snd .id)
  have hs : LiftsOn (fun z => z.2.s) (U ×ˢ V) := .snd (.fst (.snd .id))
  have hl : LiftsOn (fun z => c z.1) (U ×ˢ V) :=
    hc.comp (.fst .id) (fun _ h => h.1)
  have hr := hl.add (.const (2*K.pi))
  have win (x) (hx : x ∈ U) : Hits.Window p (w x) (c x) :=
    let ⟨a, h⟩ := album x hx
    a.window h
  refine ⟨V, {
    compact := cv
    contains hx he := v _ ((win _ hx).limited ((win _ hx).mem.mp he))
    closed := ((DetectOn.ne hd (.const 0)).or
      (.or (.lt hs hl) (.lt hr hs))).congr (fun _ hz => (miss (win _ hz.1)).symm)
    equiv := Finder.equiv
    unique := ?_
    apart := Finder.apart (.sub (.fst .id) (.snd .id)) _
    proximity := .high (.sub (.fst .id) (.snd .id)) 0
    inner := High.shadows
    self e := by rw [sub_self]; exact .zero
    check := .and (.high hd 0) (.and (.lt hl hs) (.lt hs hr))
    checks hx := checks (win _ hx)
    recover hx h := let ⟨a, g⟩ := album _ hx; recover a g h
  }⟩
  intro x e b hx he hb
  obtain ⟨a, g⟩ := album x hx
  rw [(win x hx).mem] at he hb
  obtain ⟨_, sh⟩ := (win x hx).limited he
  exact (a.sheet.facts g).unique he.1 sh.fst.snd.limited hb.1

end

end Tracker
end

/-!
### Liftable summands

On a focus we can detect the vector of branches. For fixed
branches, the slow calculus supplies the needed lifts; fast
oscillations and the Maslov correction pose no problem for
liftability.
-/

section

open ZoomCalc Beam Hits Resonance

namespace Tracker

variable [Zoom] {N : ℕ}
variable {A R : Type} [Reps A R] {U : Set A}

theorem branch_detect {v : A → K} (h : LiftsOn v U)
    (nz : ∀ x ∈ U, v x ≠ 0) (b : Bool) :
    DetectOn U (fun x => branch (v x) = b) := by
  cases b
  · refine (DetectOn.lt h (.const 0)).congr fun x hx => ?_
    rw [branch, decide_eq_false_iff_not, not_lt, lt_iff_le_and_ne, and_iff_left (nz x hx)]
  · exact (DetectOn.lt (.const 0) h).congr (fun _ _ => decide_eq_true_iff.symm)

theorem branches_detect {e : A → Event K N} (he : LiftsOn e U)
    (nz : ∀ x ∈ U, ∀ i, (e x).V i ≠ 0) (b : Branch N) :
    DetectOn U (fun x => branches (e x) = b) :=
  (DetectOn.forall_finite (fun i => branch_detect (he.snd.apply i)
    (fun _ h => nz _ h i) (b i))).congr fun _ _ => funext_iff.symm

variable [Request] [Design] [Forecast] {s : Stage}

variable {a : A → Score N}

theorem shape_lifts (s : Stage) (ha : LiftsOn a U)
    (hne : ∀ x ∈ U, ∀ i, (a x i).q ≠ 0) :
    LiftsOn (fun x => (a x).shape s) U := by
  refine .pi fun i => ?_
  have q := (ha.apply i).fst.snd
  have y := (ha.apply i).fst.fst.div q (fun _ h => hne _ h i)
  exact .pair (.pair (q.div (.const s.n) (fun _ _ => (n_pos s).ne'))
      (.pair y (ha.apply i).snd.fst))
    (((ha.apply i).snd.snd.add (.const (1/2))).div q.abs
      (fun _ h => abs_ne_zero.mpr (hne _ h i)))

variable {e : A → Event K N}

theorem maslov_lifts (ha : LiftsOn a U) (hw : LiftsOn (fun x => (a x).shape s) U)
    (f : ∀ x ∈ U, Focus s.toPlane ((a x).shape s) (e x)) (i : Quire N)
    (b : Bool) (hb : ∀ x ∈ U, branches (e x) i = b) :
    LiftsOn (fun x => maslov ((a x).shape s i) (a x i).level ((e x).V i)) U := by
  have q := (hw.apply i).fst.fst
  have l : LiftsOn (fun x => K.pi * (a x i).level / 2) U :=
    .div (.mul (.const _) (ha.apply i).snd.snd) (.const 2) (fun _ _ => by norm_num)
  have r := q.div q.abs (fun _ h => abs_ne_zero.mpr ((f _ h).charge i).ne)
  refine (((r.mul (.const (sgn b))).mul l).neg).congr fun x hx => ?_
  rw [maslov, ← hb x hx]
  rfl

variable [PlaneTheory] [ArcTheory] [IntegrationTheory] [ElemTheory]

theorem resonance_one (hs : s.Valid) (ha : LiftsOn a U) (he : LiftsOn e U)
    (hw : LiftsOn (fun x => (a x).shape s) U)
    (f : ∀ x ∈ U, Focus s.toPlane ((a x).shape s) (e x))
    (b : Branch N) (hb : ∀ x ∈ U, branches (e x) = b) :
    LiftsOn (fun x => resonance s (a x) (e x)) U := by
  refine .add (.mul (.const s.n) ?_) (.sum fun i _ =>
    maslov_lifts ha hw f i (b i) (fun _ h => congrFun (hb _ h) i))
  have g := Focus.root (p := s.toPlane) (N := N) (t := s.fy s.geom)
  have r := (g.fst.doPhi hs.frame.plane g.snd.doPoint (fun _ h =>
    (Focus.station h).regular) b).lifts
  exact (r.comp (hw.pair he) (fun _ h => f _ h)).congr
    fun x hx => by rw [value, hb x hx]; rfl

theorem resonance_lifts (hs : s.Valid) (ha : LiftsOn a U) (he : LiftsOn e U)
    (hw : LiftsOn (fun x => (a x).shape s) U)
    (f : ∀ x ∈ U, Focus s.toPlane ((a x).shape s) (e x)) :
    LiftsOn (fun x => resonance s (a x) (e x)) U :=
  .glue _ (branches_detect he (fun _ h i => ((f _ h).station.unit i).ne))
    (fun _ _ => ⟨_, rfl⟩) fun b =>
      resonance_one hs (ha.mono (fun _ h => h.1)) (he.mono (fun _ h => h.1))
        (hw.mono (fun _ h => h.1)) (fun _ h => f _ h.1) b (fun _ h => h.2)

variable [TransferTheory] [FilterTheory] [Tree.Theory] [OscTheory]

theorem note_lifts (hs : s.Valid) (ha : LiftsOn a U) (he : LiftsOn e U)
    (hw : LiftsOn (fun x => (a x).shape s) U)
    (f : ∀ x ∈ U, Focus s.toPlane ((a x).shape s) (e x)) :
    LiftsOn (fun x => note s (a x) (e x)) U := by
  simp only [note_eq]
  have g := (Focus.timbre_lifts (p := s.toPlane) hs.frame.plane).comp
    (hw.pair he) (fun _ h => f _ h)
  dsimp only at g
  exact g.mul (resonance_lifts hs ha he hw f).phase

attribute [local instance] chimeByHits

variable [Stencil] [StencilLaw] [SeedTheory] [GenericTheory]

/-- Liftability of the phase sum on the play locus. -/
theorem ping_lifts (hs : s.Valid) (ha : LiftsOn a U) {c : A → K} (hc : LiftsOn c U)
    (play : ∀ x ∈ U, (a x).Plays s (c x)) :
    LiftsOn (fun x => ping s (a x) (c x)) U := by
  have hw := shape_lifts s ha (fun _ h i => ((play _ h).playable.tall hs i).q_ne)
  have player x hx := Player.exists_of_plays hs (play x hx)
  obtain ⟨_, prot⟩ := protected_family hs.frame.plane hw hc
    (fun _ h => let ⟨p, g⟩ := player _ h; ⟨p.toAlbum, g⟩)
  refine prot.sum (f := fun z => note s (a z.1) z.2) ?_
  refine note_lifts hs (ha.comp (.fst .id) (fun _ h => h.1)) (.snd .id)
    (hw.comp (.fst .id) (fun _ h => h.1)) ?_
  intro z hz
  obtain ⟨p, g⟩ := player _ hz.1
  exact p.focus_of_mem g ((p.window g).mem.mp hz.2)

end Tracker
end

/-!
## Sampling masks

For finitely many masks, we want a single lattice sample where all
are heard. Recall the mask has fixed coefficients and a mixed phase
increment law at the square-root scale.

Use a sum of two rounded samples. Normalize each coefficient vector,
take shadows of phases of the separate samples, and use the mixed law
to couple them with an explicit bilinear phase. Now our nonvanishing
task fits the Spark lemma exactly.
-/

section

open ZoomCalc Resonance

variable [Request] [Design] [Forecast] [Zoom] {s : Stage}

namespace Sweep

omit [Zoom] in
private theorem gap (a : Menu) {p q} (hp : Menu.Valid p) (hq : Menu.Valid q) (lt : p < q) :
    (a.v q : ℝ)⁻¹ < (a.v p : ℝ)⁻¹ * 0.5 := by
  have r := a.one_lt hp
  have h : 2 * a.v p < a.v q :=
    calc
      _ ≤ a.v p ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right _ r
      _ ≤ a.v p ^ (a.v p + 2^4096) :=
        Nat.pow_le_pow_right (a.pos hp) (le_trans r (Nat.le_add_right ..))
      _ < _ := lt_of_lt_of_le (Slot.pow_step _) (a.step hp hq lt)
  have k : 2 * (a.v p : ℝ) < a.v q := by exact_mod_cast h
  simpa only [one_div, mul_inv_rev, show (2:ℝ)⁻¹ = 0.5 by norm_num] using
    one_div_lt_one_div_of_lt (mul_pos (by norm_num) (Nat.cast_pos.mpr (a.pos hp))) k

/-- The chirp lattice is fine at the square-root scale. -/
theorem mesh (hs : s.Valid) : Shadows (s.Q / s.n.sqrt) 0 := by
  have h : 0 < s.fy (-s.ν) - s.ny (-0.5) := by
    have g : s.ν < s.β * 0.5 :=
      gap s.m (by decide +kernel) (by decide +kernel) (by norm_num)
    rw [sub_pos, Params.ny, mul_neg]
    exact mul_lt_mul_of_pos_left (neg_lt_neg g) s.weight_pos
  exact ((hs.Q_price.div (sqrt_price s).low).high h).shadows

theorem round (hs : s.Valid) (r : ℝ) :
    ∃ u, IntK (u/s.Q) ∧ Shadows (u/s.n.sqrt) r := by
  let δ := s.Q / s.n.sqrt
  let t := K.real r / δ
  have d : δ ≠ 0 := div_ne_zero hs.Q_pos.ne' (sqrt_price s).ne_zero
  obtain ⟨z, i, l, h⟩ := IntK.exists_floor t
  refine ⟨z*s.Q, by rwa [mul_div_cancel_right₀ _ hs.Q_pos.ne'], ?_⟩
  have b : Limited (t-z) :=
    Shadows.zero.limited.squeeze Shadows.one.limited
      (sub_nonneg.mpr l) (sub_le_iff_le_add'.mpr h.le)
  obtain ⟨_, g⟩ := b
  rw [mul_div_assoc]
  apply close_sh' (Shadows.real r)
  have e := g.mul (show Shadows δ 0 from mesh hs)
  rwa [mul_zero, sub_mul, show t*δ = K.real r from div_mul_cancel₀ _ d] at e

theorem step {u r} (i : IntK (u/s.Q)) (h : Shadows (u/s.n.sqrt) r)
    (hr : |r| < 1) : Step s u := by
  have p := K.sqrt_pos.mpr (n_pos s)
  have g := h.abs.lt Shadows.one hr
  rw [abs_div, abs_of_pos p, div_lt_one p] at g
  exact ⟨i, g.le⟩

end Sweep

variable {J : Type}

namespace Mask

omit [Request] [Design] [Forecast] in
theorem normalize {I : Type} [Fintype I] [Nonempty I] (a : I → KC) :
    ∃ d, ∃ k : I → KC, (∀ i, a i = d * k i) ∧ (∀ i, Limited (k i)) ∧ (∃ i, k i = 1) := by
  obtain ⟨i, -, h⟩ := Finset.exists_max_image Finset.univ (fun j => (a j).abs) Finset.univ_nonempty
  by_cases z : a i = 0
  · refine ⟨0, fun _ => 1, ?_, fun _ => Shadows.one.limited, i, rfl⟩
    intro j
    have g := h j (Finset.mem_univ _)
    rw [z, KC.abs_zero] at g
    rw [zero_mul, KC.abs_eq_zero.mp (le_antisymm g (KC.abs_nonneg _))]
  · refine ⟨a i, fun j => a j / a i, fun _ => (mul_div_cancel₀ _ z).symm, ?_, i, div_self z⟩
    intro j
    refine limited_norm_iff.mp (Shadows.zero.limited.squeeze Shadows.one.limited
      (KC.abs_nonneg _) ?_)
    rw [KC.abs_div]
    have p := lt_of_le_of_ne (KC.abs_nonneg _) (Ne.symm (mt KC.abs_eq_zero.mp z))
    exact (div_le_one p).mpr (h _ (Finset.mem_univ _))

variable (m : Mask s J)

theorem heard_of_bright {d} {k : m.I → KC} (h : ∀ i, m.coef i = d * k i) (b : ∀ i, Limited (k i))
    {u} (g : Bright (∑ i, k i * KC.phase (m.angle i u))) :
    m.Heard u := by
  intro q p i
  simp only [signal, h, mul_assoc, ← Finset.mul_sum] at p
  rw [h]
  have r := p.div g.exactPrice.low
  rw [sub_zero, mul_div_cancel_right₀ _ g.ne] at r
  simpa only [add_zero] using r.mul (b i).price

/-- Reduction to a real mask with bilinear phase coupling.
A sample for a real argument needs only to approximate that argument
on the square-root scale. -/
theorem reduce (r : (J → ℝ) → (J → K)) (hr : ∀ x, Sweep s (r x) x) :
    ∃ a b : m.I → (J → ℝ) → ℂ,
      (∀ i y, a i y ≠ 0) ∧ (∀ x, ∃ i, b i x ≠ 0) ∧
      ∀ x y, (∑ i, b i x * (a i y * Complex.exp ((m.form i x y : ℂ)*Complex.I))) ≠ 0 →
        m.Heard (r x + r y) := by
  obtain ⟨d, k, h, t, j, l⟩ := normalize m.coef
  choose c hc using (fun i => t i)
  choose a e n using fun i x => Bright.phase (m.angle i (r x))
  have cj := hc j
  rw [l] at cj
  have ne : c j ≠ 0 := cj.uniq Shadows.one ▸ one_ne_zero
  refine ⟨a, fun i x => c i * a i x, n, fun x => ⟨j, mul_ne_zero ne (n j x)⟩, fun x y p => ?_⟩
  refine m.heard_of_bright h t ⟨_, Shadows.sum (fun i _ => ?_), p⟩
  have g := ((hc i).mul (e i x)).mul ((e i y).mul (m.mixed (hr x) (hr y) i).phase)
  rwa [← KC.phase_add, add_sub_cancel, mul_assoc, ← KC.phase_add, add_sub_cancel] at g

variable {C : Type} [Finite J] [Finite C]

/-- A sweep that hears all the masks. The samples are genuine
steps within the allowed range. -/
theorem hear (hs : s.Valid) (M : C → Mask s J) :
    ∃ u x, Sweep s u x ∧ (∀ j, Step s (u j)) ∧ ∀ c, (M c).Heard u := by
  cases nonempty_fintype J
  choose round i h using Sweep.round hs
  let r (x : J → ℝ) := round ∘ x
  have hr (x) : Sweep s (r x) x := fun _ => h _
  choose a b ha hb g using fun c => (M c).reduce r hr
  obtain ⟨x, hx, y, hy, p⟩ := Spark.simultaneous _ _ (fun c => (M c).distinguish) a b
    (Metric.ball_mem_nhds _ (by norm_num : (0:ℝ) < 1/2))
    (fun c j z _ => ha c j z) (fun c z _ => hb c z)
  have sweep := (hr x).add (hr y)
  refine ⟨_, _, sweep, fun j => Sweep.step ?_ (sweep j) ?_, fun c => g c x y (p c)⟩
  · rw [Pi.add_apply, add_div]
    exact (i _).add (i _)
  · rw [Metric.mem_ball, dist_zero_right] at hx hy
    rw [← Real.norm_eq_abs]
    exact (norm_le_pi_norm (x+y) j).trans_lt ((norm_add_le _ _).trans_lt
      ((add_lt_add hx hy).trans_le (by norm_num)))

end Mask

end

/-!
## Chime law

To sound scores, use one mask per score. For Latin readout use
one for each cut on each line, and also the cleared mask of
`Timbre`. Thus we can exploit simultaneous noncancellation
without changing the chirp arguments or measuring the proportion
of good samples.
-/

open ZoomCalc

attribute [local instance] chimeByHits

variable [Request] [Design] [Forecast]
variable [Stencil] [StencilLaw] [SeedTheory] [PlaneTheory] [Tree.Theory]
variable [ArcTheory] [IntegrationTheory] [GenericTheory] [ElemTheory] [OscTheory]
variable [TransferTheory] [FilterTheory]

theorem chimeKit [Zoom] {s : Stage} (hs : s.Valid) : ChimeKit s where
  ping_lifts _ := Tracker.ping_lifts hs (.fst .id) (.snd .id) fun _ h => h
  ping_price h :=
    let ⟨a, g⟩ := Player.exists_of_plays hs h
    a.ping_limited g
  ping_close h h' p :=
    let ⟨a, g⟩ := Player.exists_of_plays hs h
    (a.close g h'.playable p).1
  echo_price r h :=
    let ⟨a, g⟩ := Player.exists_of_plays hs h
    a.echo_price g r
  echo_close r h h' p :=
    let ⟨a, g⟩ := Player.exists_of_plays hs h
    (a.close g h'.playable p).2 _ r
  sound b c k p hk := by
    choose a g using fun i => Player.exists_of_plays hs (p i)
    obtain ⟨_, _, sw, st, r⟩ := Mask.hear hs fun i => (a i).mask (g i) (hk i)
    exact ⟨_, st, fun i => (a i).mask_heard (g i) (hk i) sw (r i)⟩
  latin {R} {_} b c d w e h p p' z hit target arc bound := by
    choose a g using fun l => Player.exists_of_plays hs (p l)
    choose a' g' using fun l => Player.exists_of_plays hs (p' l)
    let M : Option (Line ⊕ Line) → Mask s Cell
      | some (.inl l) => (a l).mask (g l) l.injective
      | some (.inr l) => (a' l).mask (g' l) l.injective
      | none => Clef.mask a g R w
    obtain ⟨u, _, sw, st, r⟩ := Mask.hear hs M
    have nz l := (a l).mask_heard (g l) l.injective sw (r (some (.inl l)))
    have nz' l := (a' l).mask_heard (g' l) l.injective sw (r (some (.inr l)))
    exact Clef.readout a g h z sw (r none) nz (bound u st nz nz') hit target arc

public section

theorem chimeLaw : ChimeLaw where
  kit := chimeKit

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.J.Det.chimeLaw

end

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Det
