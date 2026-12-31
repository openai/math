module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.SecondCarveLeading
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.Output
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondTailDeck
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Config.SecondReady
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.Formal -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.Bake.FinishBond -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymAlgebra -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.BookAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondVenueAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.CalcPolyAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcHSum -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEstPi -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.ScrollEst -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.Harmonic -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.SecondTailFinish -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvJetAlgebra -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.Foundation -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Corner.Transmit.Site -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.CalcLog

-- internal

/-!
# High-order focused insertion

For carving we use the all-orders construction
with a high starting order for radiation, over a stable root. `Bond` already
handles most of the evaluation for *any* parameter in the unit disk.
What's left here is continuity of the outputs modulo negligible errors.

* Everything below `Near` concerns two negligibly close parameters `z, z'`.
* `Disk.read`: a linear reading of any live coefficient preserves this closeness,
  provided it's moderate on the disk. Indeed it interpolates exactly by `Band`,
  with moderate node count and Lipschitz constants.
* `Disk.book` handles power series evaluation.
* `Disk.sheet` handles Fourier evaluation. Apply interpolation *after* weighting
  by the small monomial (important in the corner; no bound on the bare
  coefficient needed), but *before* inserting the phase.
* With these, the evaluation of the mock solution preserves closeness, both
  outside and through corner rooms (`Disk.metric`). Final corrections change
  metric and slots negligibly; profile continuity comes from the coherence
  provision in batch finishing.

Thus we only need parameter regularity upstairs at the linear readings.
No continuity of every choice in finishing or recurrence is assumed.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus

set_option autoImplicit false

-- begin internal

noncomputable section

namespace Bake
open scoped Dominance
open Gauge Veil
open scoped Accelerate

variable {c : Source.Config} {j : Job c} {v : j.Venue} {K : Scale}
  {x : ℋ Sp}

local notation "ω" => (K.val)

/-! ## Carving: continuity on the interpolation ball -/

variable {E : Type} [NormedAddCommGroup E]

def Near (K : Scale) (x y : ℋ E) := K.Negl (x - y)

namespace Near

variable {a b a' b' : ℋ E}

lemma refl : Near K a a := Scale.Negl.refl

lemma symm (h : Near K a b) : Near K b a := Scale.Negl.symm h

lemma trans (h : Near K a b) (h' : Near K b a') : Near K a a' := Scale.Negl.trans h h'

lemma congr' (h : Near K a b) (ea : Ev (a' = a)) (eb : Ev (b' = b)) : Near K a' b' :=
  Scale.Negl.congr h ((ea.and eb).mono fun e => congrArg₂ _ e.1.symm e.2.symm)

lemma add (ha : Near K a a') (hb : Near K b b') : Near K (a+b) (a'+b') :=
  (Scale.Negl.add ha hb).congr (Ev.all (sub_add_sub_comm _ _ _ _))

lemma smul [NormedSpace ℝ E] {r : ℋ ℝ} (h : Near K a b) (m : K.Modt r) :
    Near K (r • a) (r • b) := by
  unfold Near at *
  simp only [← smul_sub]
  dominance only [h, m]

lemma re {a b : ℋ ℂ} (h : Near K a b) : Near K a.re b.re :=
  Scale.Negl.mono_norm (Scale.Negl.norm h) (Ev.all (Complex.abs_re_le_norm (a-b)))

lemma pi {ι : Type} [Fintype ι] {a b : ℋ (ι → E)} (h : ∀ i, Near K (a i) (b i)) :
    Near K a b := fun d => Scale.Bd.pi fun i => h i d

lemma mul {a b x y : ℋ ℂ} (h : Near K a b) (mx : K.Modt x)
    (g : Near K x y) (mb : K.Modt b) :
    Near K (a*x) (b*y) :=
  ((Scale.Negl.mul_modt h mx).add (mb.mul_negl g)).congr (Ev.all (by intro; ring))

lemma cis {x y : ℋ ℝ} (h : Near K x y) {i : ℋ Tone} (hi : K.g.Dom (i.n : ℋ ℝ) 1) :
    Near K (i.cis x) (i.cis y) := by
  have m : K.g.Dom (i.cis x - i.cis y) (1*1*‖x-y‖) := dom_segment fun z _ =>
    ⟨(Tone.cis_est hi z).1.diff le_top,
      fun j => ((Tone.cis_est hi z).pd (l := 0) j le_top).val⟩
  unfold Near at *
  dominance only [h, m]

lemma sum {ι : Type} {s : ℋ (Finset ι)} {a b : ℋ (ι → E)}
    (hs : K.g.Dom (s.card : ℋ ℝ) 1)
    (h : ∀ i : ℋ ι, Ev (i ∈ s) → Near K (a i) (b i)) :
    Near K (∑ i ∈ s, a i) (∑ i ∈ s, b i) :=
  (Scale.Negl.hsum (K := K) (s := s) (f := fun i => a i - b i) (by dominance only [hs]) h).congr
    (Ev.all (Finset.sum_sub_distrib _ _))

end Near

variable [NormedSpace ℝ E] {N : ℕ}

open Nodes in
lemma bound_gap {d : ℕ} {b : ℝ} {x y : X N} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1)
    (hw : ∀ i : Idx N d, dist (wt x i) (wt y i) ≤ b * dist x y)
    {f : X N → E} (hf : Fits d f) :
    ∃ z : X N, ‖z‖ ≤ 1 ∧ ‖f x - f y‖ ≤ count N d * (b * ‖x-y‖ * ‖f z‖) := by
  obtain ⟨z, _, hm⟩ := Finset.exists_max_image Finset.univ (fun i : Idx N d => ‖f (pt i)‖)
    (Finset.nonempty_of_sum_ne_zero ((sum_wt x d).trans_ne one_ne_zero))
  refine ⟨_, pt_norm z, ?_⟩
  rw [← hf x hx, ← hf y hy, interp, interp, ← Finset.sum_sub_distrib]
  refine (norm_sum_le_of_le _ (n := fun _ => b * ‖x-y‖ * ‖f (pt z)‖) ?_).trans (by simp [Idx])
  intro i hi
  rw [← sub_smul, norm_smul]
  simp only [dist_eq_norm] at hw
  exact mul_le_mul (hw i) (hm i hi) (norm_nonneg _) ((norm_nonneg _).trans (hw i))

def InDisk (z : ℋ (X N)) := Ev (‖z‖ ≤ 1)

structure Disk (v : j.Venue) (K : Scale)
    (u : ℋ (Fin N → Harp j)) (w : ℋ (X N → World j)) (z z' : ℋ (X N)) : Prop where
  band : World.Band K w
  train {z : ℋ (X N)} : InDisk z → Train v K (Harp.mix u z) (w z)
  left : InDisk z
  right : InDisk z'
  close : K.Negl (z - z')

namespace Disk

variable {ctl : ℋ (Fin N → Harp j)} {D : ℋ (X N → World j)}
  {z z' : ℋ (X N)} (h : Disk v K ctl D z z')
include h

def Live (D : ℋ (X N → World j)) (z z' : ℋ (X N)) (t : ℋ Tick) :=
  Ev (D z t ≠ 0 ∨ D z' t ≠ 0)

open Nodes in
lemma read {t : ℋ Tick} (ht : Live D z z' t)
    (L : ℋ (Leaf j →ₗ[ℝ] E)) (hb : ∀ y : ℋ (X N), InDisk y → K.Modt (L (D y t))) :
    Near K (L (D z t)) (L (D z' t)) := by
  obtain ⟨b, bound, mild⟩ := h.band.mild t (by
    evt [ht, h.left, h.right] with ht hl hr
    exact ht.elim (fun e => ⟨_, hl, e⟩) (fun e => ⟨_, hr, e⟩))
  have : Ev (∃ y : X N, ‖y‖ ≤ 1 ∧
      ‖L (D z t) - L (D z' t)‖ ≤ count N t.degree * (b * ‖z-z'‖ * ‖L (D y t)‖)) := by
    evt [h.left, h.right, h.band.fits, mild] with hl hr f m
    exact bound_gap hl hr (fun i => m.2 i _ _ hl hr) ((f t).map L)
  obtain ⟨y, hy⟩ := Ev.exists_iff.mp this
  unfold Near
  dominance only [mild.mono And.left, bound, hy.mono And.right, hb y (hy.mono And.left), h.close,
    show Ev (0 ≤ (count N t.degree : ℝ)) from Ev.all (Nat.cast_nonneg _)]

lemma ticks : ∃ s : ℋ (Finset Tick), Ev (∀ t, t ∈ s ↔ D z t ≠ 0 ∨ D z' t ≠ 0) := by
  refine (Ev.exists_iff (r := fun s : Finset Tick => ∀ t, t ∈ s ↔ D z t ≠ 0 ∨ D z' t ≠ 0)).mp ?_
  evt [(h.train h.left).armed.finite, (h.train h.right).armed.finite] with hf hg
  exact ⟨_, fun _ => (hf.union hg).mem_toFinset⟩

lemma tones : ∃ s : ℋ (Finset Tone),
    Ev (∀ i, i ∈ s ↔ D z i.tick ≠ 0 ∨ D z' i.tick ≠ 0) := by
  classical
  obtain ⟨t, ht⟩ := h.ticks
  refine ⟨t.biUnion Tick.tones, ?_⟩
  evt [ht] with ht
  simp [ht]

lemma depth {t : ℋ Tick} (ht : Live D z z' t) : K.g.Dom (t.n : ℋ ℝ) 1 := by
  rcases Ev.or_iff.mp ht with hl | hr
  · dominance only [(h.train h.left).armed.depth t hl]
  · dominance only [(h.train h.right).armed.depth t hr]

local notation "A" => ((Focus.a ω, (0 : ℝ)))

omit h in
lemma mono_unit (t : ℋ Tick) (ht : K.g.Dom (t.n : ℋ ℝ) 1) : K.Modt (t.mono A) := by
  dominance only [(Tick.mono_est ht (unit_pair (K := K) endpoint)).val]

lemma book {B : Type} (x : ℋ B) (L : Leaf j →ₗ[ℝ] (B → E))
    (hb : ∀ t : ℋ Tick, ∀ y : ℋ (X N), InDisk y → K.Modt (L (D y t) x)) :
    Near K (Book.eval A (fun t => L (D z t)) x) (Book.eval A (fun t => L (D z' t)) x) := by
  obtain ⟨s, hs⟩ := h.ticks
  have live {t : ℋ Tick} (ht : Ev (t ∈ s)) : Live D z z' t :=
    (hs.and ht).mono fun e => (e.1 t).mp e.2
  have near : Near K (∑ t ∈ s, t.mono A • L (D z t) x) (∑ t ∈ s, t.mono A • L (D z' t) x) :=
    Near.sum (Tick.card_est fun _ ht => h.depth (live ht)) fun t ht =>
      (h.read (live ht) ((LinearMap.proj x).comp L) (hb t)).smul (mono_unit t (h.depth (live ht)))
  refine near.congr' ?_ ?_
  all_goals
    evt [hs] with hs
    rw [Book.eval_sum s _, Finset.sum_apply]
    · rfl
    intro t ht
    have e := mt (hs t).mpr ht
    simp only [not_or, not_not] at e
    simp only [e, LinearMap.map_zero]

open Rows

omit h in
lemma eval_sheet (q : Sheet) (s : Finset Tone) (hq : ∀ i ∉ s, coef i q = 0)
    (e : Two) (x : Sp) (θ : ℝ) :
    evalC e θ q x = ∑ i ∈ s, i.cis θ * (i.tick.mono e • coef i q x) := by
  rw [evalC_sum _ _ s hq, Finset.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Pi.smul_apply, smul_eq_mul, Complex.real_smul]
  ring

lemma sheet (x : ℋ Sp) {θ θ' : ℋ ℝ} (hθ : Near K θ θ')
    (L : ℋ (Tone → Leaf j →ₗ[ℝ] (Sp → ℂ)))
    (bd : ∀ i : ℋ Tone, Live D z z' i.tick → ∀ y : ℋ (X N), InDisk y →
      K.Modt (i.tick.mono A • L i (D y i.tick) x)) :
    Near K (Sheet.eval A θ ⟨fun i => L i (D z i.tick)⟩ x)
      (Sheet.eval A θ' ⟨fun i => L i (D z' i.tick)⟩ x) := by
  obtain ⟨s, hs⟩ := h.tones
  have live {i : ℋ Tone} (hi : Ev (i ∈ s)) : Live D z z' i.tick :=
    (hs.and hi).mono fun g => (g.1 i).mp g.2
  have near : Near K (∑ i ∈ s, i.cis θ * (i.tick.mono A • L i (D z i.tick) x))
      (∑ i ∈ s, i.cis θ' * (i.tick.mono A • L i (D z' i.tick) x)) := by
    refine Near.sum (Tone.card_est fun i hi => h.depth (t := i.tick) (live hi)) ?_
    intro i hi
    have dep : K.g.Dom (i.n : ℋ ℝ) 1 := h.depth (t := i.tick) (live hi)
    exact (hθ.cis dep).mul (bd i (live hi) _ h.left)
      (h.read (live hi) (i.tick.mono A • (LinearMap.proj x).comp (L i)) (bd i (live hi)))
      (by dominance only [(Tone.cis_est dep θ').val])
  refine Near.re (near.congr' ?_ ?_)
  all_goals
    evt [hs] with hs
    refine eval_sheet _ _ (fun i hi => ?_) _ _ _
    have := mt (hs i).mpr hi
    simp only [not_or, not_not] at this
    simp only [coef, this, LinearMap.map_zero]

/-! The regular region. -/

omit h [NormedSpace ℝ E] in
lemma mild {x : ℋ E} (b : K.g.Dom x 1) : K.Modt x := by dominance only [b]

lemma phase (hx : Ev (x ∈ v.exterior)) :
    Near K ((D z).scroll.phi A x) ((D z').scroll.phi A x) :=
  h.book x ⟨⟨Leaf.phase, fun _ _ => rfl⟩, fun _ _ => rfl⟩ fun t _ hy =>
    mild (((h.train hy).prep.packed.phase t).now _ (hx.mono fun g => ⟨g, trivial⟩)).val

lemma smooth [c.Ready] (hx : Ev (x ∈ j.arena)) :
    Near K (((D z).scroll.plot A).metric x) (((D z').scroll.plot A).metric x) :=
  h.book x ⟨⟨fun a => a.chord.metric, fun _ _ => rfl⟩, fun _ _ => rfl⟩ fun t _ hy =>
    mild ((h.train hy).prep.packed.metric_coeff (h.train hy).g hx t).val

lemma slots (x : ℋ ℝ) :
    Near K ((((D z).mock v ω).play j ω 0).slots x) ((((D z').mock v ω).play j ω 0).slots x) :=
  h.book x ⟨⟨fun a => a.chord.slots, fun _ _ => rfl⟩, fun _ _ => rfl⟩ fun t _ hy =>
    mild (((h.train hy).prep.packed.chord t).now.slots _ (Ev.all trivial)).val

lemma amplitude [c.Ready] (hx : Ev (x ∈ v.exterior)) {θ θ' : ℋ ℝ} (hθ : Near K θ θ') :
    Near K ((D z).scroll.V A θ x) ((D z').scroll.V A θ' x) := by
  refine Near.pi fun k => h.sheet x hθ
    (fun i => ⟨⟨fun a x => a.notes i.k x k, fun _ _ => rfl⟩, fun _ _ => rfl⟩) ?_
  intro i hi y hy
  have hg := (h.train hy).g
  have bud := budget K hg (hx.mono fun g => g.1)
  change K.Modt (_ • (D y).scroll.A i x k)
  dominance only [mono_unit _ (h.depth hi), hg.m_nonneg, bud.pos, bud.bound,
    ((((h.train hy).prep.packed.amp i).now x (hx.mono fun g => ⟨g, trivial⟩)).apply k).val]

lemma exterior [c.Ready] (hx : Ev (x ∈ v.exterior)) :
    Near K (((D z).mock v ω).metric 0 x) (((D z').mock v ω).metric 0 x) := by
  have near : Near K ((D z).scroll.evaluated ω 0 x) ((D z').scroll.evaluated ω 0 x) :=
    (h.smooth (hx.mono fun g => g.1)).add
      ((h.amplitude hx ((h.phase hx).smul (by dominance only))).smul (by dominance only))
  have eq {y : ℋ (X N)} (hy : InDisk y) :=
    (hx.and (h.train hy).prep.basic.exterior).mono fun g => g.2 0 g.1
  exact near.congr' (eq h.left) (eq h.right)

/-! Through the corners. -/

open Corner Corner.Transmit

omit h in
lemma gain (t : ℋ Tick) {b : ℋ ℂ}
    (hb : K.g.Dom b ((stepSize ω ^ (-3/4 : ℝ)) ^ t.n)) :
    K.Modt (t.mono A • b) := by
  have out : Ev (‖t.mono A * ((stepSize ω ^ (-3/4 : ℝ)) ^ t.n)‖ ≤ 1) := by
    evt [K.large 1] with hk
    have ha : 0 < a ω := Real.rpow_pos_of_pos K.pos _
    have one : a ω ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hk (by norm_num)
    change ‖a ω ^ t.n * (0 : ℝ) ^ t.δ.toNat * ((a ω ^ (-3/4 : ℝ)) ^ t.n)‖ ≤ 1
    rw [mul_right_comm, ← mul_pow, mul_comm (a ω), ← Real.rpow_add_one ha.ne',
      Real.norm_of_nonneg (by positivity)]
    exact (mul_le_of_le_one_left (by positivity) (pow_le_one₀ (by positivity)
      (Real.rpow_le_one ha.le one (by norm_num)))).trans
      (pow_le_one₀ le_rfl zero_le_one)
  dominance only [hb, out]

variable {i : j.Id} {n : ℋ ℤ}

lemma blend (site : Site (v.hub i 0) K x) (k : Front) {θ θ' : ℋ ℝ} (hθ : Near K θ θ') :
    Near K (((D z).coil i n).blend ω 0 k θ x) (((D z').coil i n).blend ω 0 k θ' x) := by
  have good (f : Face) (hf : On K x f) :=
    h.sheet (face f ω x) hθ
      (fun t => ⟨⟨fun a => a.fork i n f k t.k, fun _ _ => rfl⟩, fun _ _ => rfl⟩)
      (fun t _ _ hy => gain t.tick
        (((h.train hy).armed.lite t).slim i n |>.size _ _ (site.lit hf k)).val)
  have mv := mild (rate_veil site).val
  unfold Coil.blend
  apply Near.add
  · by_cases a : On K x .inner
    · exact (good _ a).smul mv
    unfold Near
    exact Scale.Negl.zero.congr ((veil_zero_germ a).mono fun e => by simp [e.self_of_nhds])
  · by_cases a : On K x .outer
    · exact (good _ a).smul ((show K.Modt (1 : ℋ ℝ) by dominance only).sub mv)
    unfold Near
    exact Scale.Negl.zero.congr ((veil_one_germ a).mono fun e => by simp [e.self_of_nhds])

lemma room_phase (site : Site (v.hub i 0) K x) :
    Near K (((D z).coil i n).phase (v.hub i 0) ω 0 x)
      (((D z').coil i n).phase (v.hub i 0) ω 0 x) := by
  have mw := mild site.weight.val
  have m1 : K.Modt (1 : ℋ ℝ) := by dominance only
  unfold Coil.phase
  exact Near.refl.add ((((h.blend site _ .refl).smul mw).add
    ((h.blend site _ .refl).smul (m1.sub mw))).smul (mild site.s_small))

lemma interior [c.Ready] (hx : Ev (x ∈ v.wideRoom i n)) (ha : Ev (x ∈ j.arena)) :
    Near K (((D z).mock v ω).metric 0 x) (((D z').mock v ω).metric 0 x) := by
  have left := (h.train h.left).prep
  have right := (h.train h.right).prep
  have site : Site (v.hub i 0) K (v.into i n x) := ⟨left.hub i, left.dom hx⟩
  refine Near.congr' ?_
    ((left.room_metric hx).mono fun e => e.self_of_nhds 0)
    ((right.room_metric hx).mono fun e => e.self_of_nhds 0)
  refine Near.pi fun k =>
    (Near.add ?_ (h.blend site _ .refl)).add
      ((h.blend site _ ((h.room_phase site).smul (by dominance only))).smul (mild p_small))
  refine Near.congr' ?_ (left.room_regular hx k) (right.room_regular hx k)
  exact fun a => (h.smooth ha a).coord k

lemma metric [c.Ready] (hx : Ev (x ∈ j.arena)) :
    Near K (((D z).mock v ω).metric 0 x) (((D z').mock v ω).metric 0 x) := by
  by_cases box : Ev (x ∈ j.boxes v.half)
  · have larger : Ev (x ∈ j.boxes (2*v.half)) :=
      box.mono fun g => Job.boxes_mono (by linarith only [(h.train h.left).s.half_pos]) g
    obtain ⟨i, hi⟩ := Ev.exists_finite.mp larger
    obtain ⟨n, hn⟩ := Ev.exists_iff.mp hi
    exact h.interior (i := i) (n := -n) (hn.mono fun g => by
      simpa [Job.Venue.wideRoom] using g) hx
  exact h.exterior (hx.and (Ev.not_iff.mpr box))

lemma mix (hu : ∀ i : Fin N, Harp.OK j K 0 (ctl i)) (i : j.Id) (k : ℤ)
    (x : ℋ Sp) (hx : Ev (Label x)) :
    Near K (Harp.mix ctl z i k x) (Harp.mix ctl z' i k x) := by
  unfold Near
  simp only [Harp.mix, Finset.sum_apply, Pi.smul_apply, ← Finset.sum_sub_distrib, ← sub_smul]
  intro a
  refine Scale.Bd.sum _ fun m _ => ?_
  have hz : K.Bd a (z m - z' m) := (h.close a).coord m
  dominance only [hz, ((hu m).sym i k x hx).val]

end Disk

end Bake
end

-- end internal

variable {c : Source.Config} {j : Job c} {v : j.Venue}

/-- Focused family on the parameter disk (high-order job).
Execution with pinned output, tracked lead and continuity modulo negligible errors. -/
public theorem carving [c.Ready] (order : 8 ≤ j.order)
    (sound : v.Sound) (seams : v.Seams)
    (deck : j.root.Deck j.D) (cover : tsupport j.root.profile ⊆ j.box)
    (stable : j.root.Stable)
    {K : Scale} {N : ℕ} (u : ℋ (Fin N → Harp j))
    (hu : ∀ i : Fin N, Harp.OK j K 0 (u i)) :
    ∃ p : ℋ (X N → Aug.Play c), Together j K p ∧
      ∀ z : ℋ (X N), Ev (‖z‖ ≤ 1) → Output j K (p z) ∧ Lead v K (Harp.mix u z) (p z) := /-impl-/ by
  have hg : Ground j := ⟨deck, ⟨v, sound⟩, cover⟩
  obtain ⟨D, hb, hw⟩ := carve_formal order hg sound seams stable u hu
  have ht (z : ℋ (X N)) (hz : Bake.InDisk z) : Bake.Train v K (Harp.mix u z) (D z) :=
    ⟨hg, sound, seams, by omega, (hw z hz).1, (hw z hz).2, by intro; omega⟩
  obtain ⟨p, done, coh⟩ :=
    Mock.batch hg sound order (Harp.mix u) (fun z => World.mock v K.val (D z))
      (fun z hz => ⟨(ht z hz).harp, (ht z hz).prep.prepared⟩)
  refine ⟨p, ?_, fun z hz => ⟨(ht z hz).output (done z hz), (ht z hz).lead (done z hz) (by omega)⟩⟩

  -- Continuity survives corrections
  intro z z' hl hr close
  have h : Bake.Disk v K u D z z' := ⟨hb, ht _, hl, hr, close⟩
  refine ⟨coh _ _ hl hr (h.mix hu) (fun _ hx => h.phase hx), ?_, ?_⟩
  · intro t
    have gap {y : ℋ (X N)} (hy : Bake.InDisk y) :
        Bake.Near K ((p y).slots t) (((World.mock v K.val (D y)).play j K.val 0).slots t) :=
      fun a => Scale.Bd.of_dom ((done y hy).slot_change t a).val
    exact (gap hl).trans ((h.slots t).trans (gap hr).symm)
  · intro x hx
    have gap {y : ℋ (X N)} (hy : Bake.InDisk y) :
        Bake.Near K ((p y).pull x) ((World.mock v K.val (D y)).metric 0 x) :=
      fun a => Scale.Bd.of_dom ((done y hy).change x hx a).val
    exact (gap hl).trans ((h.metric hx).trans (gap hr).symm)

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus
