module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tube.ProfileRays
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tube.Room
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsIFT
import Mathlib.Analysis.Normed.Affine.AddTorsor

/-!
# Ray coordinates in the periodic slab

See ADS, `atube`, “Phases, profiles and changes of coordinates”.

First part: qualitative chart geometry, for a single tube problem (`Loaded`) and
with parameter dependence (`Rack`). The phase coordinate need not
lift globally. We trivialize by `liftRay`, a version of `back` shifted
to a chosen phase window; this is a smooth local inverse. We work in
the cover by ray-coordinate discs when convenient; periodic fields
compactly supported in the transverse direction go to globally smooth
spacetime fields by zero extension. Finally we identify the canonical
ray frame and coframe in the indicated collar.

Second part: uniform bounds in the moving coordinates. On the slab:

* All entries of the coordinate frames and coframes extended using the
  cutoff have the background regularity (`SeasonAt` through 19).
* Charts are uniformly Lipschitz, as are local inverses on collars of
  definite width (see `rayLip`). Here the application at either end of
  the slab must work as well: we use integration on a segment in the
  slab, following a local inverse with the uniform derivative bound.
  Thus the chart hypotheses off the slab really are only qualitative.
* We provide composition lemmas for jet bounds. In particular, the
  chart change cost on jets scaled isotropically at rate at least q₀
  (in the exponent) is bounded.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tube

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

section
open SmoothBranching.Extensions
open scoped DecArith RealArith

open Ultra CEFE
open scoped Matrix _root_.ContDiff FastInstances FastInstances.Normed Fleet
open _root_.Filter Topology _root_.Set

variable {a c : ℝ} {s : Bool} {z z' x : V 4} {E : Type}

/-! ## Deck operations -/

def transverseL : V 4 →L[ℝ] V 2 := (spCLM 2).comp (spCLM 3)

lemma transverse_add (z z' : V 4) :
    transverse (z + z') = transverse z + transverse z' := rfl

lemma transverse_sub (z z' : V 4) :
    transverse (z - z') = transverse z - transverse z' := rfl

lemma transverse_norm (z : V 4) : ‖transverse z‖ ≤ ‖z‖ :=
  (norm_sp_le _).trans (norm_sp_le z)

lemma transverse_dist (z z' : V 4) : dist (transverse z) (transverse z') ≤ dist z z' :=
  (dist_sp_le ..).trans (dist_sp_le z z')

lemma disc_mono (h : a ≤ c) : disc a ⊆ disc c :=
  fun _ hz => lt_of_lt_of_le hz h

lemma disc_open (a : ℝ) : IsOpen (disc a) :=
  isOpen_lt transverseL.continuous.norm continuous_const

lemma disc_convex (a : ℝ) : Convex ℝ (disc a) := by
  have : disc a = transverseL ⁻¹' Metric.ball 0 a := by
    ext z
    rw [mem_preimage, Metric.mem_ball, dist_zero_right]
    rfl
  rw [this]
  exact (convex_ball _ _).linear_preimage transverseL.toLinearMap

lemma deckTime (k : ℤ) : deck k 0 = 0 := by simp [deck]
lemma deckPhase (k : ℤ) : deck k 1 = 2 * Real.pi * k := by simp [deck]

lemma transverse_deck (k : ℤ) : transverse (deck k) = 0 := by
  change transverse (Pi.single (0 : Fin 3).succ _) = _
  rw [transverse, sp_single_succ, sp_single_zero]

lemma deckAdd (j k : ℤ) : deck (j+k) = deck j + deck k := by
  simp [deck, mul_add, Pi.single_add]

lemma deckZero : deck 0 = 0 := by simp [deck]

lemma disc_add_deck (z : V 4) (k : ℤ) : z + deck k ∈ disc a ↔ z ∈ disc a := by
  simp only [disc, mem_ofPred, transverse_add, transverse_deck, add_zero]

lemma window_exists (z : V 4) (a : ℝ) :
    ∃! k, (z + deck k) 1 ∈ Ico (a - Real.pi) (a + Real.pi) := by
  have h := existsUnique_add_zsmul_mem_Ico Real.two_pi_pos (z 1) (a - Real.pi)
  rw [show a - Real.pi + 2 * Real.pi = a + Real.pi by rarith] at h
  simp only [Pi.add_apply, deckPhase, mul_comm (2 * Real.pi)]
  simpa only [zsmul_eq_mul] using h

abbrev Lat := Fin 3 → ℤ

lemma latAdd (j k : Lat) : lat (j+k) = lat j + lat k := by
  simp [lat, ← tx_add]
  rfl

lemma latZero : lat 0 = 0 := by
  simp [lat, ← Pi.zero_def]

lemma latNeg (k : Lat) : lat (-k) = -lat k :=
  eq_neg_of_add_eq_zero_left (by rw [← latAdd, neg_add_cancel, latZero])

lemma latTime (k : Lat) : lat k 0 = 0 := tx_zero ..

lemma latRangeClosed : IsClosed (range lat) := by
  have : range lat = {x : V 4 | x 0 = 0} ∩ ⋂ i, {x | sp x i ∈ range (Int.cast : ℤ → ℝ)} := by
    ext x
    simp only [mem_inter_iff, mem_ofPred, mem_iInter, mem_range]
    constructor
    · rintro ⟨k, rfl⟩
      exact ⟨latTime k, fun i => ⟨k i, by rw [lat, sp_tx]⟩⟩
    · rintro ⟨hx, h⟩
      choose k hk using h
      exact ⟨k, by rw [lat, funext hk, ← hx, tx_sp]⟩
  rw [this]
  exact (isClosed_eq (continuous_apply _) continuous_const).inter (isClosed_iInter fun i =>
    Int.isClosedEmbedding_coe_real.isClosed_range.preimage (continuous_apply i.succ))

lemma latTile {x y : V 4} {k m : Lat} (h : x + lat k = y + lat m)
    (hx : ‖sp x‖ ≤ 0.4) (hy : ‖sp y‖ ≤ 0.4) : k = m := by
  ext i
  have e := congrArg (fun z => sp z i) h
  simp only [sp_add, lat, sp_tx, Pi.add_apply] at e
  have x' : |sp x i| ≤ 0.4 := (norm_le_pi_norm (sp x) i).trans hx
  have y' : |sp y i| ≤ 0.4 := (norm_le_pi_norm (sp y) i).trans hy
  rw [abs_le] at x' y'
  have h₁ : k i < m i + 1 := by
    have : (k i : ℝ) < m i + 1 := by darith [x'.1, y'.2, e]
    exact_mod_cast this
  have h₂ : m i < k i + 1 := by
    have : (m i : ℝ) < k i + 1 := by darith [x'.2, y'.1, e]
    exact_mod_cast this
  exact le_antisymm (Int.le_of_lt_add_one h₁) (Int.le_of_lt_add_one h₂)

lemma ray_closed_exists {P Y : Type} [TopologicalSpace P] [TopologicalSpace Y]
    {K : Set Y} (hk : IsCompact K) {B : P → Y → Prop}
    (hb : IsClosed {q : P × Y | B q.1 q.2}) :
    IsClosed {p | ∃ y ∈ K, B p y} := by
  have : CompactSpace K := isCompact_iff_compactSpace.mp hk
  have h : IsClosed {q : P × K | B q.1 q.2} :=
    hb.preimage (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
  have e : {p | ∃ y ∈ K, B p y} = Prod.fst '' {q : P × K | B q.1 q.2} :=
    Set.ext fun p =>
      ⟨fun ⟨y, hy, h⟩ => ⟨(p, ⟨y, hy⟩), h, rfl⟩,
       by rintro ⟨⟨_, y⟩, h, rfl⟩; exact ⟨y, y.2, h⟩⟩
  rw [e]
  exact isClosedMap_fst_of_compactSpace _ h

/-! ## Tube geometry -/

section
variable [Load]

lemma tube_mono (h : a ≤ c) : tube s a ⊆ tube s c :=
  fun _ ⟨z, hz, hx⟩ => ⟨z, disc_mono h hz, hx⟩

lemma chart_mem_tube (s : Bool) (hz : z ∈ disc a) : chart s z ∈ tube s a :=
  ⟨z, hz, 0, by rw [latZero, add_zero]⟩

lemma addLat_mem_tube (x : V 4) (k : Lat) :
    x + lat k ∈ tube s a ↔ x ∈ tube s a := by
  constructor
  · rintro ⟨z, hz, m, h⟩
    exact ⟨z, hz, m + -k, by rw [latAdd, latNeg, ← add_assoc, ← h, add_neg_cancel_right]⟩
  · rintro ⟨z, hz, m, rfl⟩
    exact ⟨z, hz, m+k, by rw [latAdd, add_assoc]⟩

def solid (s : Bool) (a : ℝ) : Set (V 4) :=
  {x | ∃ z, ‖transverse z‖ ≤ a ∧ ∃ k, x = chart s z + lat k}

lemma tube_solid : tube s a ⊆ solid s a :=
  fun _ ⟨z, hz, h⟩ => ⟨z, le_of_lt hz, h⟩

lemma solid_tube (h : a < c) : solid s a ⊆ tube s c :=
  fun _ ⟨z, hz, hx⟩ => ⟨z, hz.trans_lt h, hx⟩

end

variable [Setup]

section
variable [Load]

/-- A presentation in ray coordinates (always in the disc of radius r). -/
structure OnRay (s : Bool) (x z : V 4) : Prop where
  valid : z ∈ disc r
  tile : ∃ k, x = chart s z + lat k

lemma onRay_lat (s : Bool) (hz : z ∈ disc r) (k : Lat) :
    OnRay s (chart s z + lat k) z := ⟨hz, k, rfl⟩

lemma onRay_chart (s : Bool) (hz : z ∈ disc r) :
    OnRay s (chart s z) z := ⟨hz, 0, by rw [latZero, add_zero]⟩

lemma onRay_back (hx : x ∈ tube s r) : OnRay s x (back s x) := by
  change ∃ z ∈ disc r, ∃ k, x = chart s z + lat k at hx
  rw [back, dite_eq_left hx]
  exact ⟨hx.choose_spec.1, hx.choose_spec.2⟩

lemma OnRay.mem (h : OnRay s x z) : x ∈ tube s r := ⟨z, h.valid, h.tile⟩

lemma OnRay.addLat (h : OnRay s x z) (k : Lat) : OnRay s (x + lat k) z := by
  obtain ⟨m, rfl⟩ := h.tile
  exact ⟨h.valid, m+k, by rw [latAdd, add_assoc]⟩

lemma OnRay.read (h : OnRay s x z) {f : Fld E} (hf : SpacePer f) :
    f x = f (chart s z) := by
  obtain ⟨m, rfl⟩ := h.tile
  exact hf _ _

variable [UIdx]

lemma OnRay.time (h : OnRay s x z) (L : Loaded) : x 0 = z 0 := by
  obtain ⟨k, rfl⟩ := h.tile
  rw [Pi.add_apply, latTime, add_zero, (L.ray s).time]

lemma OnRay.inSlab (h : OnRay s x z) (L : Loaded) : x ∈ slab ↔ z ∈ slab := by
  simp only [slab, slabTo, mem_ofPred, h.time L]

lemma Loaded.slab_chart (L : Loaded) (s : Bool) (z : V 4) :
    chart s z ∈ slab ↔ z ∈ slab := by
  simp only [slab, slabTo, mem_ofPred, (L.ray s).time]

lemma OnRay.addDeck (h : OnRay s x z) (L : Loaded) (k : ℤ) :
    OnRay s x (z + deck k) :=
  ⟨(disc_add_deck ..).mpr h.valid, by simp only [(L.ray s).turn]; exact h.tile⟩

lemma OnRay.same {t : Bool} (h : OnRay s x z) (L : Loaded) (h' : OnRay t x z') :
    chart s z = chart t z' := by
  obtain ⟨k, rfl⟩ := h.tile
  obtain ⟨m, e⟩ := h'.tile
  obtain rfl := latTile e ((L.ray s).bound _ h.valid) ((L.ray t).bound _ h'.valid)
  exact add_right_cancel e

lemma OnRay.deck_unique (h : OnRay s x z) (L : Loaded) (h' : OnRay s x z') :
    ∃ k, z' = z + deck k :=
  (L.ray s).inj z h.valid z' h'.valid (h'.same L h)

lemma OnRay.same_transverse (h : OnRay s x z) (L : Loaded) (h' : OnRay s x z') :
    transverse z = transverse z' := by
  obtain ⟨k, rfl⟩ := h.deck_unique L h'
  rw [transverse_add, transverse_deck, add_zero]

lemma OnRay.backDeck (h : OnRay s x z) (L : Loaded) :
    ∃ k, back s x = z + deck k :=
  h.deck_unique L (onRay_back h.mem)

lemma OnRay.backTransverse (h : OnRay s x z) (L : Loaded) :
    transverse (back s x) = transverse z :=
  (onRay_back h.mem).same_transverse L h

lemma OnRay.inTube (h : OnRay s x z) (L : Loaded) (ha : a ≤ r) :
    x ∈ tube s a ↔ z ∈ disc a := by
  refine ⟨?_, fun hz => ⟨z, hz, h.tile⟩⟩
  rintro ⟨z', hz', e⟩
  change ‖transverse z‖ < a
  rw [h.same_transverse L (z' := z') ⟨disc_mono ha hz', e⟩]
  exact hz'

lemma OnRay.inSolid (h : OnRay s x z) (L : Loaded) (ha : a < r) :
    x ∈ solid s a ↔ ‖transverse z‖ ≤ a := by
  refine ⟨?_, fun hz => ⟨z, hz, h.tile⟩⟩
  rintro ⟨z', hz', e⟩
  rw [h.same_transverse L (z' := z') ⟨hz'.trans_lt ha, e⟩]
  exact hz'

lemma Loaded.sideTube (L : Loaded) (hx : x ∈ slab) (ht : x ∈ tube s r) :
    6 ≤ side x := by
  have h := onRay_back ht
  rw [h.read L.sideFine.periodic]
  exact L.clear s _ ((h.inSlab L).mp hx) h.valid

end

/-! ### Closed collars, also jointly with parameters -/

variable [UIdx]

section
variable {P : Type} [TopologicalSpace P] {D : P → Load}

private lemma solid_joint
    (hc : Continuous (fun q : P × V 4 => @chart (D q.1) s q.2))
    (hl : ∀ p, @Loaded _ _ (D p)) :
    IsClosed {q : P × V 4 | q.2 ∈ @solid (D q.1) s a} := by
  let K := Icc (-Real.pi) Real.pi ×ˢ Metric.closedBall (0 : V 2) a
  let g (q : P × V 4) (y : ℝ × V 2) :=
    q.2 - @chart (D q.1) s (tx (q.2 0) (tx y.1 y.2))
  have cg : Continuous (fun t : (P × V 4) × (ℝ × V 2) => g t.1 t.2) :=
    continuous_fst.snd.sub (hc.comp (continuous_fst.fst.prodMk
      (((continuous_apply 0).comp continuous_fst.snd).tx
        (continuous_snd.fst.tx continuous_snd.snd))))
  have e : {q : P × V 4 | q.2 ∈ @solid (D q.1) s a} =
      {q | ∃ y ∈ K, g q y ∈ range lat} := by
    ext ⟨p, x⟩
    let : Load := D p
    simp only [mem_ofPred]
    constructor
    · rintro ⟨z, hz, k, hx⟩
      obtain ⟨j, hj, _⟩ := window_exists z 0
      let v := z + deck j
      have hv : ‖transverse v‖ ≤ a := by
        rw [show v = z + deck j from rfl, transverse_add, transverse_deck, add_zero]
        exact hz
      have he : x = chart s v + lat k := by
        rw [show v = z + deck j from rfl, ((hl p).ray s).turn]; exact hx
      have ht : x 0 = v 0 := by
        rw [he, Pi.add_apply, latTime, add_zero, ((hl p).ray s).time]
      rw [zero_add, zero_sub] at hj
      refine ⟨(v 1, transverse v), ⟨⟨hj.1, hj.2.le⟩,
        mem_closedBall_zero_iff.mpr hv⟩, k, ?_⟩
      change lat k = x - chart s (tx (x 0) (tx ((sp v) 0) (sp (sp v))))
      rw [ht, tx_sp, tx_sp, he, add_sub_cancel_left]
    · rintro ⟨y, ⟨_, hy⟩, k, hk⟩
      refine ⟨tx (x 0) (tx y.1 y.2), ?_, k, ?_⟩
      · rw [transverse, sp_tx, sp_tx]
        exact mem_closedBall_zero_iff.mp hy
      · rw [hk]
        exact (add_sub_cancel ..).symm
  rw [e]
  exact ray_closed_exists (isCompact_Icc.prod (isCompact_closedBall ..))
    (latRangeClosed.preimage cg)

end

lemma Rack.solid_closed (R : Rack) (s : Bool) (a : ℝ) :
    IsClosed {q : Par × V 4 | q.2 ∈ vary (solid s a) q.1} :=
  solid_joint (R.chartCts s).joint R.loaded

section
variable [Load]

lemma Loaded.solid_closed (L : Loaded) (s : Bool) (a : ℝ) : IsClosed (solid s a) :=
  (solid_joint (P := Unit) ((L.chartCd s).continuous.comp continuous_snd)
    (fun _ => L)).preimage (continuous_const (y := ()) |>.prodMk continuous_id)

lemma Loaded.closedTube (L : Loaded) (s : Bool) (a : ℝ) :
    closure (tube s a) ⊆ solid s a :=
  closure_minimal tube_solid (L.solid_closed s a)

lemma Loaded.closure_tube (L : Loaded) (h : a < c) :
    closure (tube s a) ⊆ tube s c :=
  (L.closedTube s a).trans (solid_tube h)

end

/-! ## Local inverses -/

section
variable [Load]

/-- Lift the back coordinates, choosing phase near that of z.
Used near the image of z. -/
def liftRay (s : Bool) (z : V 4) : Fld (V 4) :=
  fun x => back s x + deck (window_exists (back s x) (z 1)).choose

lemma OnRay.lift_near (h : OnRay s x z') (L : Loaded)
    (hz : z' 1 ∈ Ico (z 1 - Real.pi) (z 1 + Real.pi)) :
    liftRay s z x = z' := by
  obtain ⟨k, rfl⟩ := (onRay_back h.mem).deck_unique L h
  have e := (window_exists (back s x) (z 1)).choose_spec.2 k hz
  rw [liftRay, ← e]

lemma OnRay.lift (h : OnRay s x z) (L : Loaded) :
    liftRay s z x = z :=
  h.lift_near L ⟨sub_le_self _ Real.pi_pos.le, lt_add_of_pos_right _ Real.pi_pos⟩

end

omit [Setup] [UIdx] in
private lemma jac_inv {f : Fld (V 4)} (hd : (jacmat f z).det ≠ 0) :
    (fderiv ℝ f z).IsInvertible := by
  have hu := (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hd)
  have hi : Function.Injective (fderiv ℝ f z).toLinearMap := by
    intro x y h
    exact Matrix.mulVec_injective_of_isUnit hu (by rw [jacmat_mulVec, jacmat_mulVec]; exact h)
  exact ⟨ContinuousLinearEquiv.ofBijective _ (LinearMap.ker_eq_bot.mpr hi)
    (LinearMap.range_eq_top.mpr (LinearMap.injective_iff_surjective.mp hi)), rfl⟩

omit [UIdx] in
private lemma atWindow (hz : z ∈ disc r) :
    ∀ᶠ v in 𝓝 z, v ∈ disc r ∧ v 1 ∈ Ico (z 1 - Real.pi) (z 1 + Real.pi) :=
  ((disc_open r).eventually_mem hz).and ((continuous_apply 1).continuousAt.eventually
    (Ico_mem_nhds (sub_lt_self _ Real.pi_pos) (lt_add_of_pos_right _ Real.pi_pos)))

lemma Loaded.lift_left [Load] (L : Loaded) (s : Bool) (hz : z ∈ disc r) (k : Lat) :
    ∀ᶠ v in 𝓝 z, liftRay s z (chart s v + lat k) = v :=
  (atWindow hz).mono fun _ hv => (onRay_lat s hv.1 k).lift_near L hv.2

private lemma lift_joint {P : Type} [TopologicalSpace P] {D : P → Load} {p : P}
    (hl : ∀ a, @Loaded _ _ (D a))
    (hc : TendsCAt ∞ (𝓝 p) (fun a => @chart (D a) s) (@chart (D p) s) z)
    (hz : z ∈ disc r) {k : Lat} (hx : x = @chart (D p) s z + lat k) :
    TendsCAt ∞ (𝓝 p) (fun a => @liftRay _ (D a) s z) (@liftRay _ (D p) s z) x ∧
    (∀ᶠ q in 𝓝 p ×ˢ 𝓝 x,
      letI := D q.1
      liftRay s z q.2 ∈ disc r ∧ q.2 = chart s (liftRay s z q.2) + lat k) := by
  let := D p
  let f a v := @chart (D a) s v + lat k
  have tf : TendsCAt ∞ (𝓝 p) f (f p) z := hc.add tendsCAt_fixed
  have hd : (fderiv ℝ (f p) z).IsInvertible := by
    unfold f
    rw [fderiv_add_const]
    exact jac_inv (((hl p).ray s).det z hz)
  have n : (1 : ℕ∞ω) ≤ ∞ := by simp
  have ev := (tendsto_snd (f := 𝓝 p)).eventually (atWindow hz)
  rw [show x = f p z from hx]
  constructor
  · refine tf.inverse n hd (ev.mono fun q h => ?_) ((hl p).lift_left s hz k)
    let := D q.1
    exact (onRay_lat s h.1 k).lift_near (hl _) h.2
  · rw [← tf.map_eq n hd, eventually_map]
    refine ev.mono fun q h => ?_
    let := D q.1
    change liftRay s z (chart s q.2 + lat k) ∈ disc r ∧
      _ = chart s (liftRay s z (chart s q.2 + lat k)) + lat k
    rw [(onRay_lat s h.1 k).lift_near (hl _) h.2]
    exact ⟨h.1, rfl⟩

section
variable [Load]

lemma OnRay.lift_cd (h : OnRay s x z) (L : Loaded) :
    ContDiffAt ℝ ∞ (liftRay s z) x := by
  obtain ⟨k, e⟩ := h.tile
  exact (lift_joint (p := ()) (fun _ => L) (L.chartCd s).contDiffAt.tendsCAt
    h.valid e).1.contDiffAt

lemma Loaded.lift_right (L : Loaded) (hz : z ∈ disc r) {k : Lat}
    (hx : x = chart s z + lat k) :
    ∀ᶠ y in 𝓝 x, liftRay s z y ∈ disc r ∧ y = chart s (liftRay s z y) + lat k :=
  (tendsto_const_nhds.prodMk tendsto_id).eventually
    (lift_joint (p := ()) (fun _ => L) (L.chartCd s).contDiffAt.tendsCAt hz hx).2

lemma OnRay.lift_on (h : OnRay s x z) (L : Loaded) :
    ∀ᶠ y in 𝓝 x, OnRay s y (liftRay s z y) := by
  obtain ⟨k, e⟩ := h.tile
  exact (L.lift_right h.valid e).mono fun _ h => ⟨h.1, k, h.2⟩

lemma OnRay.lift_cont (h : OnRay s x z) (L : Loaded) :
    Tendsto (liftRay s z) (𝓝 x) (𝓝 z) :=
  by simpa only [ContinuousAt, h.lift L] using (h.lift_cd L).continuousAt

lemma Loaded.open_tube (L : Loaded) (s : Bool) (ha : a ≤ r) : IsOpen (tube s a) := by
  apply isOpen_iff_mem_nhds.mpr
  rintro x ⟨z, hz, hx⟩
  have h : OnRay s x z := ⟨disc_mono ha hz, hx⟩
  filter_upwards [h.lift_on L, h.lift_cont L ((disc_open a).mem_nhds hz)] with y hy hz
  exact ⟨_, hz, hy.tile⟩

end

namespace Rack
variable {p : Par}

lemma lift_tends (R : Rack) (h : vary (OnRay s x z) p) :
    TendsCAt ∞ (𝓝 p) (vary (liftRay s z)) (vary (liftRay s z) p) x := by
  let := data p
  change OnRay s x z at h
  obtain ⟨k, e⟩ := h.tile
  exact (lift_joint R.loaded (R.chartCts s p _) h.valid e).1

lemma lift_on (R : Rack) (h : vary (OnRay s x z) p) :
    ∀ᶠ q in 𝓝 p ×ˢ 𝓝 x, vary (OnRay s q.2 (liftRay s z q.2)) q.1 := by
  let := data p
  change OnRay s x z at h
  obtain ⟨k, e⟩ := h.tile
  exact (lift_joint R.loaded (R.chartCts s p _) h.valid e).2.mono fun q h =>
    letI := data q.1
    show OnRay s q.2 _ from ⟨h.1, k, h.2⟩

end Rack

/-! ## Fields from ray coordinates -/

section
variable [Load] [Zero E] {f : Fld E}

omit [UIdx] in
lemma viaRay_off (f : Fld E) (hx : x ∉ tube s r) :
    viaRay s f x = 0 := ite_eq_right hx

lemma OnRay.via_eq (h : OnRay s x z) (L : Loaded) (hp : RayPer f) :
    viaRay s f x = f z := by
  obtain ⟨k, e⟩ := h.backDeck L
  rw [viaRay, ite_eq_left h.mem, e, hp]

lemma Loaded.via_chart (L : Loaded) (s : Bool) (hp : RayPer f) (hz : z ∈ disc r) :
    viaRay s f (chart s z) = f z :=
  (onRay_chart s hz).via_eq L hp

lemma Loaded.via_periodic (L : Loaded) (s : Bool) (hp : RayPer f) :
    SpacePer (viaRay s f) := by
  intro x k
  by_cases hx : x ∈ tube s r
  · have h := onRay_back hx
    rw [(h.addLat k).via_eq L hp, h.via_eq L hp]
  · rw [viaRay_off _ (mt (addLat_mem_tube ..).mp hx), viaRay_off _ hx]

omit [UIdx] in
lemma viaRay_supp
    (hs : ∀ z ∈ disc r, z ∉ disc a → f z = 0) (hx : x ∉ tube s a) :
    viaRay s f x = 0 := by
  by_cases h : x ∈ tube s r
  · rw [viaRay, ite_eq_left h]
    have ht := onRay_back h
    exact hs _ ht.valid fun hz => hx ⟨_, hz, ht.tile⟩
  · exact viaRay_off _ h

end

section
variable [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma OnRay.cd [Load] (h : OnRay s x z) (L : Loaded) {f : Fld E}
    (hp : SpacePer f) (hf : ContDiffAt ℝ ∞ (f ∘ chart s) z) :
    ContDiffAt ℝ ∞ f x := by
  refine (ContDiffAt.comp x (g := f ∘ chart s) ?_ (h.lift_cd L)).congr_of_eventuallyEq ?_
  · rw [h.lift L]; exact hf
  · exact (h.lift_on L).mono fun _ hy => hy.read hp

omit [UIdx] in
lemma congr_joint {p : Par} {f g : Par → Fld E}
    (hf : TendsCAt ∞ (𝓝 p) f (f p) x)
    (h : ∀ᶠ q in 𝓝 p ×ˢ 𝓝 x, g q.1 q.2 = f q.1 q.2) :
    TendsCAt ∞ (𝓝 p) g (g p) x :=
  hf.congr (h.mono fun _ h => h.symm)
    (((tendsto_const_nhds.prodMk tendsto_id).eventually h).mono fun _ h => h.symm)

lemma Rack.tends_of_chart (R : Rack) {f : Par → Fld E} {p : Par}
    (h : vary (OnRay s x z) p) (hp : ∀ q, SpacePer (f q))
    (hf : TendsCAt ∞ (𝓝 p) (fun q => f q ∘ vary (chart s) q)
      (f p ∘ vary (chart s) p) z) :
    TendsCAt ∞ (𝓝 p) f (f p) x := by
  let g q := f q ∘ vary (chart s) q
  apply congr_joint ((R.lift_tends h).andThen (g := g) (g₀ := g p) ?_)
  · refine (R.lift_on h).mono fun q hq => ?_
    let := data q.1
    exact OnRay.read hq (hp _)
  · let := data p
    change TendsCAt _ _ _ _ (liftRay s z x)
    rw [OnRay.lift h (R.loaded p)]
    exact hf

lemma Loaded.via_fine [Load] (L : Loaded) (s : Bool) (ha : a < r)
    {f : Fld E} (hp : RayPer f)
    (hs : ∀ z ∈ disc r, z ∉ disc a → f z = 0)
    (hf : ∀ z ∈ disc r, ContDiffAt ℝ ∞ f z) :
    Fine (viaRay s f) := by
  have hper := L.via_periodic s hp
  refine ⟨contDiff_iff_contDiffAt.mpr fun x => ?_, hper⟩
  by_cases hx : x ∈ tube s r
  · have h := onRay_back hx
    exact h.cd L hper ((hf _ h.valid).congr_of_eventuallyEq
      (((disc_open r).eventually_mem h.valid).mono fun _ hy => L.via_chart s hp hy))
  · have h := (L.solid_closed s a).isOpen_compl.eventually_mem
      (show x ∈ (solid s a)ᶜ from fun hy => hx (solid_tube ha hy))
    exact contDiffAt_const.congr_of_eventuallyEq (h.mono fun _ hy =>
      viaRay_supp hs fun h => hy (tube_solid h))

lemma Rack.avoid (R : Rack) {p : Par} (hx : x ∉ vary (tube s r) p) (ha : a < r) :
    ∀ᶠ q in 𝓝 p ×ˢ 𝓝 x, q.2 ∉ vary (solid s a) q.1 := by
  let := data p
  rw [← nhds_prod_eq]
  exact (R.solid_closed s a).isOpen_compl.mem_nhds
    (show x ∉ solid s a from fun hy => hx (solid_tube ha hy))

lemma Rack.via_family (R : Rack) (s : Bool) (ha : a < r)
    {f : Par → Fld E} (hp : ∀ p, RayPer (f p))
    (hs : ∀ p z, z ∈ disc r → z ∉ disc a → f p z = 0)
    (hf : ∀ p z, z ∈ disc r → TendsCAt ∞ (𝓝 p) f (f p) z) :
    Family (fun p => vary (viaRay s (f p)) p) := by
  have hper (p : Par) : SpacePer (vary (viaRay s (f p)) p) :=
    letI := data p
    Loaded.via_periodic (R.loaded p) s (hp p)
  refine ⟨fun p x => ?_, hper⟩
  let := data p
  by_cases hx : x ∈ tube s r
  · have h := onRay_back hx
    apply R.tends_of_chart (s := s) (z := back s x) h hper
    apply congr_joint (hf _ _ h.valid)
    refine (tendsto_snd.eventually ((disc_open r).eventually_mem h.valid)).mono fun q hy => ?_
    let := data q.1
    exact Loaded.via_chart (R.loaded _) s (hp _) hy
  · apply congr_joint (f := fun _ _ => 0) tendsCAt_fixed
    refine (R.avoid (p := p) (s := s) hx ha).mono fun q hy => ?_
    let := data q.1
    exact viaRay_supp (s := s) (hs q.1) fun h => hy (tube_solid h)

end

/-! ## Cutoffs -/

section
omit [Setup] [UIdx]

lemma rayCut_one (ha : 0 ≤ a) (hc : a < c) (hz : ‖transverse z‖ ≤ a) :
    rayCut a c z = 1 := by
  refine Finset.prod_eq_one fun i _ => Real.smoothTransition.one_of_one_le
    ((one_le_div (sub_pos.mpr (pow_lt_pow_left₀ hc ha (by decide)))).mpr
      (sub_le_sub_left ?_ _))
  exact sq_le_sq.mpr ((norm_le_pi_norm (transverse z) i).trans (hz.trans (le_abs_self _)))

lemma rayCut_zero (ha : 0 ≤ a) (hc : a < c) (hz : z ∉ disc c) :
    rayCut a c z = 0 := by
  change ¬ ‖transverse z‖ < c at hz
  have cp := ha.trans_lt hc
  rw [pi_norm_lt_iff cp, not_forall] at hz
  obtain ⟨i, hi⟩ := hz
  exact Finset.prod_eq_zero (Finset.mem_univ i) (Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr (sq_le_sq.mpr (by rw [abs_of_pos cp]; exact not_lt.mp hi)))
      (sub_nonneg.mpr (pow_le_pow_left₀ ha hc.le _))))

def rim (a c : ℝ) (y : V 2) : ℝ :=
  ∏ i, Real.smoothTransition ((c^2 - y i ^ 2) / (c^2 - a^2))

lemma rim_cd : ContDiff ℝ ∞ (rim a c) :=
  contDiff_prod fun i _ => Real.smoothTransition.contDiff.comp
    ((contDiff_const.sub ((contDiff_apply ℝ ℝ i).pow 2)).div_const _)

lemma rayCut_cd : ContDiff ℝ ∞ (rayCut a c) :=
  rim_cd.comp transverseL.contDiff

lemma rayCut_per : RayPer (rayCut a c) := by
  intro z k
  simp only [rayCut, transverse_add, transverse_deck, add_zero]

lemma RayPer.smul [SMul ℝ E] {f : Fld ℝ} {g : Fld E} (hf : RayPer f) (hg : RayPer g) :
    RayPer (fun z => f z • g z) :=
  fun z k => by simp only [hf z k, hg z k]

end

section
variable [Load]

lemma Loaded.rayCut_fine (L : Loaded) (s : Bool) (ha : 0 ≤ a) (hc : a < c) (hr : c < r) :
    Fine (viaRay s (rayCut a c)) :=
  L.via_fine s hr rayCut_per (fun _ _ => rayCut_zero ha hc)
    (fun _ _ => rayCut_cd.contDiffAt)

lemma Loaded.rayCut_inner (L : Loaded) (ha : 0 ≤ a) (hc : a < c) (hr : c < r)
    (hx : x ∈ closure (tube s a)) :
    viaRay s (rayCut a c) x = 1 := by
  obtain ⟨z, hz, e⟩ := L.closedTube s a hx
  have h : OnRay s x z := ⟨hz.trans_lt (hc.trans hr), e⟩
  rw [h.via_eq L rayCut_per, rayCut_one ha hc hz]

omit [UIdx] in
lemma via_rayCut_off (ha : 0 ≤ a) (hc : a < c) (hx : x ∉ tube s c) :
    viaRay s (rayCut a c) x = 0 :=
  viaRay_supp (fun _ _ => rayCut_zero ha hc) hx

end

lemma Rack.rayCut_family (R : Rack) (s : Bool) (ha : 0 ≤ a) (hc : a < c) (hr : c < r) :
    Family (vary (viaRay s (rayCut a c))) :=
  R.via_family s hr (fun _ => rayCut_per) (fun _ _ _ => rayCut_zero ha hc)
    (fun _ _ _ => rayCut_cd.contDiffAt.tendsCAt)

section
omit [UIdx]
lemma collar_nn : 0 ≤ 0.9*r := by darith [Setup.r_pos]
lemma collar_width : 0.9*r < 0.95*r := by darith [Setup.r_pos]
lemma collar_outer : 0.95*r < r := by darith [Setup.r_pos]
lemma collar_inner : 0.9*r < r := collar_width.trans collar_outer
lemma collar_half : r/2 < 0.9*r := by darith [Setup.r_pos]
end

section
variable [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma OnRay.collar_eq [Load] (h : OnRay s x z) (L : Loaded)
    (hz : ‖transverse z‖ ≤ 0.9*r) {f : Fld E} (hp : RayPer f) :
    viaCollar s f x = f z := by
  rw [viaCollar, h.via_eq L (rayCut_per.smul hp),
    rayCut_one collar_nn collar_width hz, one_smul]

lemma Loaded.collar_fine [Load] (L : Loaded) (s : Bool) {f : Fld E} (hp : RayPer f)
    (hf : ∀ z ∈ disc r, ContDiffAt ℝ ∞ f z) :
    Fine (viaCollar s f) :=
  L.via_fine s collar_outer (rayCut_per.smul hp)
    (fun _ _ hz => by rw [rayCut_zero collar_nn collar_width hz, zero_smul])
    (fun z hz => rayCut_cd.contDiffAt.smul (hf z hz))

lemma Rack.collar_family (R : Rack) (s : Bool) {f : Par → Fld E}
    (hp : ∀ p, RayPer (f p))
    (hf : ∀ p z, z ∈ disc r → TendsCAt ∞ (𝓝 p) f (f p) z) :
    Family (fun p => vary (viaCollar s (f p)) p) :=
  R.via_family s collar_outer (fun p => rayCut_per.smul (hp p))
    (fun _ _ _ hz => by rw [rayCut_zero collar_nn collar_width hz, zero_smul])
    (fun p z hz => rayCut_cd.contDiffAt.tendsCAt.smul (hf p z hz))

end

/-! ## Coordinate frame -/

open scoped Matrix.Norms.Elementwise FastInstances.Elementwise

omit [Setup] [UIdx] in
lemma RayPer.pd [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Fld E} (hf : RayPer f) (i : Fin 4) : RayPer (pd i f) := by
  intro z k
  have h : (fun y => f (y + deck k)) = f := funext fun y => hf y k
  unfold SmoothBranching.pd
  rw [← fderiv_comp_add_right, h]

def dualRow (i : Fin 4) (m : Mat 4 4) : V 4 := m⁻¹ i

omit [Setup] [UIdx] in
lemma dualRow_cd (i : Fin 4) {m : Mat 4 4} (h : m.det ≠ 0) :
    ContDiffAt ℝ ∞ (dualRow i) m := by
  have : ContDiff ℝ ∞ (fun m : Mat 4 4 => m i) := contDiff_apply ℝ _ _
  exact this.contDiffAt.comp m (contDiffAt_matrix_inv h)

namespace Loaded
variable [Load]

lemma chart_per (L : Loaded) (s : Bool) : RayPer (chart s) :=
  (L.ray s).turn

lemma jac_per (L : Loaded) (s : Bool) : RayPer (jacmat (chart s)) :=
  fun z k => Matrix.ext fun i j => congrFun ((L.chart_per s).pd j z k) i

lemma row_per (L : Loaded) (s : Bool) (i : Fin 4) :
    RayPer (dualRow i ∘ jacmat (chart s)) :=
  fun z k => congrArg (dualRow i) (L.jac_per s z k)

lemma along_fine (L : Loaded) (s : Bool) (i : Fin 4) : Fine (along s i) :=
  L.collar_fine s ((L.chart_per s).pd i)
    (fun _ _ => ((L.chartCd s).pd i (by simp)).contDiffAt)

lemma across_fine (L : Loaded) (s : Bool) (i : Fin 4) : Fine (across s i) :=
  L.collar_fine s (L.row_per s i) (fun z hz =>
    (dualRow_cd i ((L.ray s).det z hz)).comp z
      ((L.chartCd s).contDiffAt.jacmat (by simp)))

lemma beam_fine (L : Loaded) (s : Bool) : Fine (beam s) := L.along_fine s 0
lemma optic_fine (L : Loaded) (s : Bool) : Fine (optic s) := L.across_fine s 1

end Loaded

namespace Rack

lemma jac_cts (R : Rack) (s : Bool) : Cts (vary (jacmat (chart s))) := by
  intro p x
  apply TendsCAt.pi
  intro i
  apply TendsCAt.pi
  intro j
  exact ((R.chartCts s).pd j p x).post (contDiff_apply ℝ ℝ i).contDiffAt

lemma along_family (R : Rack) (s : Bool) (i : Fin 4) :
    Family (vary (along s i)) :=
  R.collar_family s (f := vary (pd i (chart s))) (fun p =>
    letI := data p
    (Loaded.chart_per (R.loaded p) s).pd i)
    (fun p z _ => (R.chartCts s).pd i p z)

lemma across_family (R : Rack) (s : Bool) (i : Fin 4) :
    Family (vary (across s i)) :=
  R.collar_family s (f := vary (dualRow i ∘ jacmat (chart s))) (fun p =>
    letI := data p
    Loaded.row_per (R.loaded p) s i)
    (fun p z hz =>
      letI := data p
      have L : Loaded := R.loaded p
      (R.jac_cts s p z).post (dualRow_cd i ((L.ray s).det z hz)))

lemma beam_family (R : Rack) (s : Bool) : Family (vary (beam s)) :=
  R.along_family s 0

lemma optic_family (R : Rack) (s : Bool) : Family (vary (optic s)) :=
  R.across_family s 1

end Rack

variable [Load]

namespace OnRay

lemma along_eq (h : OnRay s x z) (L : Loaded) (hz : ‖transverse z‖ ≤ 0.9*r) (i : Fin 4) :
    along s i x = pd i (chart s) z :=
  h.collar_eq L hz ((L.chart_per s).pd i)

lemma across_eq (h : OnRay s x z) (L : Loaded) (hz : ‖transverse z‖ ≤ 0.9*r) (i : Fin 4) :
    across s i x = (jacmat (chart s) z)⁻¹ i :=
  h.collar_eq L hz (L.row_per s i)

lemma beam_eq (h : OnRay s x z) (L : Loaded) (hz : ‖transverse z‖ ≤ 0.9*r) :
    beam s x = pd 0 (chart s) z :=
  h.along_eq L hz 0

lemma frame_eq (h : OnRay s x z) (L : Loaded) : frame x = frame (chart s z) := by
  rw [frame, frame, h.read L.refFine.periodic]

lemma pairing_eq (h : OnRay s x z) (L : Loaded) (u v : V 4) :
    pairing x u v = pairing (chart s z) u v := by
  unfold pairing
  rw [h.frame_eq L]

lemma jac_lift (h : OnRay s x z) (L : Loaded) :
    jacmat (liftRay s z) x = (jacmat (chart s) z)⁻¹ := by
  obtain ⟨k, rfl⟩ := h.tile
  let g y := chart s y + lat k
  have gi : liftRay s z ∘ g =ᶠ[𝓝 z] id := L.lift_left s h.valid k
  have dg : DifferentiableAt ℝ g z :=
    ((L.chartCd s).differentiable (by simp) z).add_const _
  have je : jacmat g z = jacmat (chart s) z := by
    ext i j
    rw [jacmat_apply, jacmat_apply, pd, pd]
    unfold g
    rw [fderiv_add_const]
  refine (Matrix.inv_eq_left_inv ?_).symm
  have dl : DifferentiableAt ℝ (liftRay s z) (g z) :=
    (h.lift_cd L).differentiableAt (by simp)
  change jacmat _ (g z) * _ = _
  rw [← je, ← jacmat_comp dl dg, gi.jacmat_eq, jacmat_id]

end OnRay

namespace Loaded

lemma dual_frame (L : Loaded) (hx : x ∈ tube s (0.9*r)) (i j : Fin 4) :
    across s i x ⬝ᵥ along s j x = if i = j then 1 else 0 := by
  obtain ⟨z, hz, hx⟩ := hx
  have h : OnRay s x z := ⟨disc_mono collar_inner.le hz, hx⟩
  rw [h.along_eq L (le_of_lt hz), h.across_eq L (le_of_lt hz)]
  change ((jacmat (chart s) z)⁻¹ * jacmat (chart s) z) i j = _
  rw [Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr ((L.ray s).det z h.valid)),
    Matrix.one_apply]

lemma along_time (L : Loaded) (hx : x ∈ tube s (0.9*r)) (i : Fin 4) :
    along s i x 0 = if 0 = i then 1 else 0 := by
  obtain ⟨z, hz, hx⟩ := hx
  have h : OnRay s x z := ⟨disc_mono collar_inner.le hz, hx⟩
  rw [h.along_eq L (le_of_lt hz),
    ← pd_apply ((L.chartCd s).differentiable (by simp) z), funext (L.ray s).time,
    pd_proj]

lemma beam_time (L : Loaded) (hx : x ∈ tube s (0.9*r)) :
    beam s x 0 = 1 := by rw [beam, L.along_time hx, ite_eq_left rfl]

lemma across_time (L : Loaded) (hx : x ∈ tube s (0.9*r)) (i : Fin 4) :
    across s 0 x i = if 0 = i then 1 else 0 := by
  obtain ⟨z, hz, hx⟩ := hx
  have h : OnRay s x z := ⟨disc_mono collar_inner.le hz, hx⟩
  have e : (fun y => liftRay s z y 0) =ᶠ[𝓝 x] (fun y => y 0) :=
    (h.lift_on L).mono fun _ hy => (hy.time L).symm
  rw [h.across_eq L (le_of_lt hz), ← h.jac_lift L, jacmat_apply,
    ← pd_apply ((h.lift_cd L).differentiableAt (by simp)), (e.pd i).eq_of_nhds,
    pd_proj]

lemma beam_optical (L : Loaded) (hx : x ∈ slab) (ht : x ∈ tube s (0.9*r))
    (i : Fin 4) (hi : i ≠ 1) :
    pairing x (beam s x) (along s i x) = 0 := by
  obtain ⟨z, hz, ht⟩ := ht
  have h : OnRay s x z := ⟨disc_mono collar_inner.le hz, ht⟩
  rw [h.pairing_eq L, h.beam_eq L (le_of_lt hz), h.along_eq L (le_of_lt hz)]
  exact L.optical s _ ((h.inSlab L).mp hx) h.valid i hi

end Loaded
end

/-! ## Uniform estimates -/

open scoped FilterAll

open Ultra CEFE
open scoped Matrix ContDiff FastInstances FastInstances.Normed Fleet

open Filter Topology Set
open scoped Matrix.Norms.Elementwise FastInstances.Elementwise NNReal

variable [Setup]
variable {s t : Bool} {a c p v : ℝ} {n : ℕ} {E : Type}
variable {x z z' : Hy (V 4)}

section
variable [Pick]

/-- Ray presentation on the slab, in the ultrapower. -/
structure RayPt (s : Bool) (x z : Hy (V 4)) : Prop where
  onRay : Ev (OnRay s x z)
  slabX : Ev (x ∈ slab)

namespace RayPt

lemma of_back (hx : Ev (x ∈ slab)) (ht : Ev (x ∈ tube s r)) :
    RayPt s x (back s x) :=
  ⟨ht.mono fun hi => onRay_back hi, hx⟩

variable [Ready]

lemma of_chart (s : Bool) (hz : Ev (z ∈ slab ∩ disc r)) :
    RayPt s (chart s z) z :=
  ⟨hz.mono fun hi => onRay_chart s hi.2,
    filter_all _ => ((¡loaded).slab_chart ..).mpr (¡hz).1⟩

lemma slabZ (h : RayPt s x z) : Ev (z ∈ slab ∩ disc r) :=
  filter_all _ => ⟨((¡h.onRay).inSlab ¡loaded).mp ¡h.slabX, (¡h.onRay).valid⟩

lemma lifted (h : RayPt s x z) : Ev (liftRay s z x = z) :=
  filter_all _ => (¡h.onRay).lift ¡loaded

lemma lift_on (h : RayPt s x z) : Ev (∀ᶠ y in 𝓝 x, OnRay s y (liftRay s z y)) :=
  filter_all _ => (¡h.onRay).lift_on ¡loaded

/-- For applying the overlap estimates. -/
lemma overlap (h : RayPt s x z) (h' : RayPt t x z') :
    Ev (z ∈ slab ∩ disc r ∧ z' ∈ disc r ∧ chart s z = chart t z') :=
  filter_all _ => ⟨¡h.slabZ, (¡h'.onRay).valid, (¡h.onRay).same ¡loaded ¡h'.onRay⟩

end RayPt

variable [Ready]

lemma beam_margin (hst : s ≠ t) (hx : Ev (x ∈ slab))
    (hs : Ev (x ∈ tube s (0.9*r))) (ht : Ev (x ∈ tube t (0.9*r))) :
    1 ≲ pairing x (beam s x) (beam t x) := by
  have hs' := RayPt.of_back hx (hs.mono fun hi => tube_mono collar_inner.le hi)
  have ht' := RayPt.of_back hx (ht.mono fun hi => tube_mono collar_inner.le hi)
  refine (given.transverseMargin _ _ _ _ hst (hs'.overlap ht')).trans
    (.of_abs_le ?_)
  filter_upwards [loaded, hs'.onRay, ht'.onRay, hs, ht] with _ L h h' hs ht
  have hz := (h.inTube L collar_inner.le).mp hs
  have hz' := (h'.inTube L collar_inner.le).mp ht
  rw [h.pairing_eq L, h.beam_eq L (le_of_lt hz), h'.beam_eq L (le_of_lt hz')]

/-! ## Background regularity -/

lemma chart_season (s : Bool) (hz : Ev (z ∈ slab ∩ disc r)) :
    SeasonAt q₀ 20 (chart s) z :=
  (given.chartTame s).season hz (filter_all _ => ((¡loaded).chartCd s).contDiffAt)

lemma RayPt.lift_season (h : RayPt s x z) :
    SeasonAt q₀ 20 (fun y => liftRay s z y - liftRay s z x) x := by
  obtain ⟨k, hk⟩ := ev_exists.mp (h.onRay.mono fun hi => hi.tile)
  let y : Hy (V 4) := -lat k + x
  let u : HF (V 4) := fun v => liftRay s z (lat k + v)
  have ey [UIdx] : lat k + y = x := add_neg_cancel_left _ _
  have eu : Ev (u y = z) := by simpa only [u, ey] using h.lifted
  have hy : Ev (u y ∈ slab ∩ disc r) :=
    filter_all _ => by rw [¡eu]; exact ¡h.slabZ
  have hs : SeasonAt q₀ 20 (fun v => u v - u y) y := by
    refine (chart_season s hy).inverse ?_ (given.discMargin _ _ hy) ?_ ?_
    · exact q₀_pos.le
    · filter_upwards [loaded, h.onRay] with _ L hi
      have : ContDiffAt ℝ ∞ (liftRay s z) (lat k + y) := by
        rw [ey]; exact hi.lift_cd L
      exact (this.comp y (f := fun v => lat k + v)
        (contDiffAt_const.add contDiffAt_id)).of_le (by simp)
    · filter_upwards [loaded, h.onRay, hk] with _ L hi hk
      have t : Tendsto (fun v => lat k + v) (𝓝 y) (𝓝 x) := by
        rw [← ey]; exact continuousAt_const.add continuousAt_id
      refine (t.eventually (L.lift_right hi.valid hk)).mono fun v hv => ?_
      apply add_right_cancel (b := lat k)
      exact hv.2.symm.trans (add_comm _ _)
  simpa only [u, ey, add_neg_cancel_left] using hs.translate (-lat k) (x := x)

end

lemma transverse_season (hp : 0 ≤ p) (hz : Ev (z ∈ disc r)) :
    SeasonAt p n transverse z := by
  have hb : ‖transverse z‖ ≲ 1 :=
    bound_one_iff.mpr ⟨r, hz.mono fun hi => by rw [abs_norm]; exact le_of_lt hi⟩
  refine (((SeasonAt.displacement hp).lin transverseL).add (.const hb)).congr
    (.of_forall ?_)
  intro _
  exact Eventually.of_forall fun y => (sub_add_cancel (transverse y) (transverse z)).symm

lemma rayCut_season (hp : 0 ≤ p) (hz : Ev (z ∈ disc r)) :
    SeasonAt p n (rayCut a c) z :=
  (transverse_season hp hz).smooth rim_cd

section
variable [Pick] [Ready]

section
variable [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {f : HF E}

lemma RayPt.post_lift (h : RayPt s x z) (hp : q₀ ≤ p) (hn : n < 20)
    (hf : SeasonAt p (n+1) f z) : SeasonAt p (n+1) (f ∘ liftRay s z) x :=
  (hf.congr_point (h.lifted.mono fun hi => hi.symm)).comp_centered
    ((h.lift_season.mono hn).rate hp)

lemma RayPt.season_of_chart (h : RayPt s x z) (hp : q₀ ≤ p) (hn : n < 20)
    (per : Ev (SpacePer f)) (hf : SeasonAt p (n+1) (f ∘ chart s) z) :
    SeasonAt p (n+1) f x :=
  (h.post_lift hp hn hf).congr
    (filter_all _ => (¡h.lift_on).mono fun _ hy => hy.read ¡per)

omit [Pick] [Ready] [NormedSpace ℝ E] in
lemma Loaded.via_off_germ [UIdx] [Load] (L : Loaded) (ha : a < r) {f : Fld E}
    (hs : ∀ z ∈ disc r, z ∉ disc a → f z = 0) {y : V 4} (hy : y ∉ tube s r) :
    viaRay s f =ᶠ[𝓝 y] 0 :=
  (isClosed_closure.isOpen_compl.eventually_mem
    (show y ∈ (closure (tube s a))ᶜ from fun h => hy (L.closure_tube ha h))).mono
      fun _ h => viaRay_supp hs fun hm => h (subset_closure hm)

lemma via_season (s : Bool) (ha : a < r) (hp : q₀ ≤ p) (hn : n < 20)
    (per : Ev (RayPer f)) (hs : Ev (∀ z ∈ disc r, z ∉ disc a → f z = 0))
    (hf : ∀ z : Hy (V 4), Ev (z ∈ slab ∩ disc r) → SeasonAt p (n+1) f z)
    (hx : Ev (x ∈ slab)) :
    SeasonAt p (n+1) (viaRay s f) x := by
  by_cases ht : Ev (x ∈ tube s r)
  · have h := RayPt.of_back hx ht
    exact (h.post_lift hp hn (hf _ h.slabZ)).congr (filter_all _ =>
      (¡h.lift_on).mono fun _ hy => hy.via_eq ¡loaded ¡per)
  · have ht' := ev_not.mpr ht
    exact (SeasonAt.const (.const (‖(0:E)‖))).congr
      (filter_all _ => (¡loaded).via_off_germ ha ¡hs ¡ht')

lemma collar_season [FiniteDimensional ℝ E] (s : Bool) (hp : q₀ ≤ p) (hn : n < 20)
    (per : Ev (RayPer f))
    (hf : ∀ z : Hy (V 4), Ev (z ∈ slab ∩ disc r) → SeasonAt p (n+1) f z)
    (hx : Ev (x ∈ slab)) :
    SeasonAt p (n+1) (viaCollar s f) x :=
  via_season s collar_outer hp hn (per.mono fun hi => rayCut_per.smul hi)
    (.of_forall (fun _ _ h => by rw [rayCut_zero collar_nn collar_width h, zero_smul]))
    (fun z hz => ((rayCut_season (q₀_pos.le.trans hp) (ev_and.mp hz).2).pair
      (hf z hz)).smooth (contDiff_fst.smul contDiff_snd)) hx

end

lemma along_season (s : Bool) (i : Fin 4) (hx : Ev (x ∈ slab)) :
    SeasonAt q₀ 19 (along s i) x :=
  collar_season s le_rfl (by decide) (filter_all _ => ((¡loaded).chart_per s).pd i)
    (fun _ hz => (chart_season s hz).pd i) hx

lemma across_season (s : Bool) (i : Fin 4) (hx : Ev (x ∈ slab)) :
    SeasonAt q₀ 19 (across s i) x :=
  collar_season s le_rfl (by decide) (filter_all _ => (¡loaded).row_per s i)
    (fun z hz =>
      have hj := (chart_season s hz).jacmat
      hj.postWithin (within_det hj.val (given.discMargin s z hz)) (fun _ => dualRow_cd i))
    hx

lemma beam_season (s : Bool) (hx : Ev (x ∈ slab)) :
    SeasonAt q₀ 19 (beam s) x :=
  along_season s 0 hx

lemma optic_season (s : Bool) (hx : Ev (x ∈ slab)) :
    SeasonAt q₀ 19 (optic s) x :=
  across_season s 1 hx

lemma via_rayCut_season (s : Bool) (ha : 0 ≤ a) (hc : a < c) (hr : c < r)
    (hx : Ev (x ∈ slab)) :
    SeasonAt q₀ 20 (viaRay s (rayCut a c)) x :=
  via_season s hr le_rfl (by decide) (.of_forall rayCut_per)
    (.of_forall (fun _ _ => rayCut_zero ha hc))
    (fun _ hz => rayCut_season q₀_pos.le (ev_and.mp hz).2) hx

omit [Pick] [Ready] in
lemma season_to_spot [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Zone} {f : HF E} (hf : Ev (Fine f))
    (h : ∀ x : Hy (V 4), Ev (x ∈ S) → SeasonAt p n f x) :
    Spot S p 0 f :=
  .ofTilt hf fun x hx => by
    simp only [Real.rpow_zero]
    exact (h x hx).tilt.mono_budget loss.base_le

lemma along_spot (s : Bool) (i : Fin 4) : Spot slab q₀ 0 (along s i) :=
  season_to_spot (filter_all _ => (¡loaded).along_fine s i) (fun _ => along_season s i)

lemma across_spot (s : Bool) (i : Fin 4) : Spot slab q₀ 0 (across s i) :=
  season_to_spot (filter_all _ => (¡loaded).across_fine s i) (fun _ => across_season s i)

lemma beam_spot (s : Bool) : Spot slab q₀ 0 (beam s) := along_spot s 0
lemma optic_spot (s : Bool) : Spot slab q₀ 0 (optic s) := across_spot s 1

end

/-! ## Isotropic pullback -/

section
variable {B : Budget} {A R : Hy ℝ}
variable [NormedAddCommGroup E] [NormedSpace ℝ E] {f : HF E}

lemma SeasonAt.displacement_tilt (hf : SeasonAt p (n+1) f x)
    (hr : w ^ (-p) ≲[B] R) :
    TiltAt B R⁻¹ (fun _ => R) (fun y => f y - f x) x := by
  have h := (hf.tilt.mono_budget B.base_le).mono_rate (fun _ => hr)
  exact .centered_of_pd h.nz h.cd fun i =>
    (((hf.pd i).tilt.mono_budget B.base_le).mono_rate fun _ => hr).mono
      (.of_abs_le (filter_all _ => by rw [inv_mul_cancel₀ ((¡h.nz) i)]))

lemma comp_regular {g : HF (V 4)} (hf : TiltAt B A (fun _ => R) f (g x))
    (hg : SeasonAt p (n+1) (fun y => g y - g x) x)
    (hr : w ^ (-p) ≲[B] R) :
    TiltAt B A (fun _ => R) (f ∘ g) x := by
  have ht := hg.displacement_tilt hr
  simp only [sub_self, sub_zero] at ht
  exact hf.comp_coord ht.nz fun i => ht.apply i

variable [Pick] [Ready]

lemma tilt_comp_chart (s : Bool) (hz : Ev (z ∈ slab ∩ disc r))
    (hr : w ^ (-q₀) ≲[B] R)
    (hf : TiltAt B A (fun _ => R) f (chart s z)) :
    TiltAt B A (fun _ => R) (f ∘ chart s) z :=
  comp_regular hf (chart_season s hz).centered hr

lemma RayPt.tilt_lift (h : RayPt s x z)
    (hr : w ^ (-q₀) ≲[B] R) (hf : TiltAt B A (fun _ => R) f z) :
    TiltAt B A (fun _ => R) (f ∘ liftRay s z) x :=
  comp_regular (hf.congr_point (h.lifted.mono fun hi => hi.symm)) h.lift_season hr

lemma RayPt.tilt_of_chart (h : RayPt s x z)
    (hr : w ^ (-q₀) ≲[B] R) (per : Ev (SpacePer f))
    (hf : TiltAt B A (fun _ => R) (f ∘ chart s) z) :
    TiltAt B A (fun _ => R) f x :=
  (h.tilt_lift hr hf).congr (filter_all _ => (¡h.lift_on).mono fun _ hy => hy.read ¡per)

lemma Spot.tilt_chart (hf : Spot slab p v f) (hp : q₀ ≤ p) (s : Bool)
    (hz : Ev (z ∈ slab ∩ disc r)) :
    TiltAt loss (w ^ v) (fun _ => w ^ (-p)) (f ∘ chart s) z :=
  tilt_comp_chart s hz (wp_bound (neg_le_neg hp)) (hf.tilt (RayPt.of_chart s hz).slabX)

lemma spot_of_chart (s : Bool) (hp : q₀ ≤ p) (hf : Ev (Fine f))
    (ho : Ev (∀ y ∉ tube s r, f =ᶠ[𝓝 y] 0))
    (he : ∀ z : Hy (V 4), Ev (z ∈ slab ∩ disc r) →
      TiltAt loss (w ^ v) (fun _ => w ^ (-p)) (f ∘ chart s) z) :
    Spot slab p v f := by
  refine .ofTilt hf fun x hx => ?_
  by_cases ht : Ev (x ∈ tube s r)
  · have h := RayPt.of_back hx ht
    exact h.tilt_of_chart (wp_bound (neg_le_neg hp)) (hf.mono fun hi => hi.periodic)
      (he _ h.slabZ)
  · exact (TiltAt.zero (rate_nz p)).congr (filter_all _ => (¡ho) _ ¡(ev_not.mpr ht))

lemma spot_via (s : Bool) (hp : q₀ ≤ p) (ha : a < r)
    (per : Ev (RayPer f)) (hs : Ev (∀ z ∈ disc r, z ∉ disc a → f z = 0))
    (hf : Ev (∀ z ∈ disc r, ContDiffAt ℝ ∞ f z))
    (he : ∀ z : Hy (V 4), Ev (z ∈ slab ∩ disc r) →
      TiltAt loss (w ^ v) (fun _ => w ^ (-p)) f z) :
    Spot slab p v (viaRay s f) :=
  spot_of_chart s hp (filter_all _ => (¡loaded).via_fine s ha ¡per ¡hs ¡hf)
    (filter_all _ => fun _ hy => (¡loaded).via_off_germ ha ¡hs hy)
    (fun z hz => (he z hz).congr (filter_all _ =>
      ((disc_open r).eventually_mem (¡hz).2).mono fun _ hy => (¡loaded).via_chart s ¡per hy))

lemma spot_collar (s : Bool) (hp : q₀ ≤ p)
    (per : Ev (RayPer f)) (hf : Ev (∀ z ∈ disc r, ContDiffAt ℝ ∞ f z))
    (he : ∀ z : Hy (V 4), Ev (z ∈ slab ∩ disc r) →
      TiltAt loss (w ^ v) (fun _ => w ^ (-p)) f z) :
    Spot slab p v (viaCollar s f) :=
  spot_via s hp collar_outer (per.mono fun hi => rayCut_per.smul hi)
    (.of_forall (fun _ _ h => by rw [rayCut_zero collar_nn collar_width h, zero_smul]))
    (hf.mono fun hi _ hz => rayCut_cd.contDiffAt.smul (hi _ hz))
    (fun z hz => by
      have h := (rayCut_season (a := 0.9*r) (c := 0.95*r) (n := 0)
        (q₀_pos.le.trans hp) (ev_and.mp hz).2).tilt.mono_budget loss.base_le
      simpa only [one_mul] using h.smul (he z hz))

end

/-! ## Uniform inverse collar -/

structure RayLip [UIdx] [Load] (s : Bool) (a c : ℝ) (C : ℝ≥0) (d : ℝ) : Prop where
  fwd : LipschitzOnWith C (chart s) (slab ∩ disc r)
  inv {z : V 4} {k : Lat} {y : V 4} :
    z ∈ slab ∩ disc a → y ∈ slab → dist y (chart s z + lat k) < d →
    ∃ v ∈ disc c, y = chart s v + lat k ∧
      dist v z ≤ C * dist y (chart s z + lat k)

open AffineMap Metric

omit [Setup] in
/-- Follow a local inverse along a segment using a common derivative
bound. No uniqueness hypothesis is needed. -/
lemma follow_segment {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [ProperSpace X]
    {f : X → X} {z y : X} {T : Set X} {C : ℝ≥0}
    (cf : Continuous f) (cv : Convex ℝ T) (hz : f z ∈ T) (hy : y ∈ T)
    (h : ∀ v ∈ closedBall z (C * dist (f z) y), f v ∈ T →
      ∀ᶠ p in 𝓝 (f v), ∃ w, f w = p ∧ dist w v ≤ C * dist p (f v)) :
    ∃ v, f v = y ∧ dist v z ≤ C * dist (f z) y := by
  let d := dist (f z) y
  let g : ℝ → X := lineMap (f z) y
  have cg : Continuous g := lineMap_continuous
  let K := closedBall z (C * d)
  let S := {t : ℝ | ∃ v ∈ K, f v = g t ∧ dist v z ≤ C * (t * d)}
  have hc : IsClosed S :=
    ray_closed_exists (isCompact_closedBall ..)
      ((isClosed_eq (cf.comp continuous_snd) (cg.comp continuous_fst)).inter
        (isClosed_le (continuous_snd.dist continuous_const)
          (continuous_const.mul (continuous_fst.mul continuous_const))))
  have h₀ : 0 ∈ S :=
    ⟨z, mem_closedBall_self (mul_nonneg C.coe_nonneg dist_nonneg),
      (lineMap_apply_zero ..).symm, by rw [dist_self, zero_mul, mul_zero]⟩
  suffices Icc 0 1 ⊆ S by
    obtain ⟨v, _, e, b⟩ := this (right_mem_Icc.mpr zero_le_one)
    rw [one_mul] at b
    exact ⟨v, e.trans (lineMap_apply_one ..), b⟩
  apply (hc.inter isClosed_Icc).Icc_subset_of_forall_mem_nhdsWithin h₀
  rintro t ⟨⟨v, hv, e, b⟩, hl, hr⟩
  have he := h v hv (e.symm ▸ cv.mapsTo_lineMap hz hy ⟨hl, hr.le⟩)
  rw [e] at he
  filter_upwards [mem_nhdsWithin_of_mem_nhds (cg.continuousAt.eventually he),
    self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (ge_mem_nhds hr)] with t' h' gt le
  obtain ⟨w, ew, bw⟩ := h'
  have gdist : dist (g t') (g t) = (t'-t)*d := by
    unfold g d
    rw [dist_lineMap_lineMap, Real.dist_eq,
      abs_of_pos (sub_pos.mpr gt)]
  have bw' := (dist_triangle w v z).trans (add_le_add bw b)
  rw [← mul_add, gdist, ← add_mul, sub_add_cancel] at bw'
  exact ⟨w, bw'.trans (mul_le_mul_of_nonneg_left
    (mul_le_of_le_one_left dist_nonneg le) C.coe_nonneg), ew, bw'⟩

private lemma rayLip_aux [UIdx] [Load] (L : Loaded) (ha : a < c) (hc : c ≤ r)
    (C : ℝ≥0) (cp : 0 < (C : ℝ))
    (hf : ∀ z ∈ slab ∩ disc r, ‖fderiv ℝ (chart s) z‖ < C)
    (hi : ∀ x ∈ slab, ∀ z, OnRay s x z → ‖fderiv ℝ (liftRay s z) x‖ < C) :
    RayLip s a c C ((c-a)/C) := by
  constructor
  · exact (convex_slabTo.inter (disc_convex r)).lipschitzOnWith_of_nnnorm_fderiv_le
      (fun z _ => (L.chartCd s).differentiable (by simp) z)
      (fun z hz => (hf z hz).le)
  · intro z k y hz hy hd
    let f (z : V 4) := chart s z + lat k
    have good {v} (hv : dist v z ≤ C * dist (f z) y) : v ∈ disc c := by
      have hd' : C * dist (f z) y < c-a := by
        rw [mul_comm, dist_comm]
        exact (lt_div_iff₀ cp).mp hd
      have h := ((norm_sub_norm_le _ _).trans (le_of_eq (dist_eq_norm _ _).symm)).trans
        ((transverse_dist v z).trans hv)
      exact (sub_lt_sub_iff_right _).mp
        ((h.trans_lt hd').trans (sub_lt_sub_left hz.2 c))
    have hz' : OnRay s (f z) z :=
      onRay_lat s (disc_mono (ha.le.trans hc) hz.2) k
    suffices ∃ v, f v = y ∧ dist v z ≤ C * dist (f z) y by
      obtain ⟨v, e, b⟩ := this
      exact ⟨v, good b, e.symm, by rw [dist_comm y]; exact b⟩
    apply follow_segment ((L.chartCd s).continuous.add continuous_const)
      convex_slabTo ((hz'.inSlab L).mpr hz.1) hy
    intro v hv hx
    have h : OnRay s (f v) v := onRay_lat s (disc_mono hc (good hv)) k
    obtain ⟨u, hu, lip⟩ := ((h.lift_cd L).hasStrictFDerivAt
      (by simp)).exists_lipschitzOnWith_of_nnnorm_lt C (hi _ hx _ h)
    filter_upwards [hu, L.lift_right h.valid (s := s) (x := f v) (k := k) rfl] with p hp ep
    have b := lip.dist_le_mul p hp _ (mem_of_mem_nhds hu)
    rw [h.lift L] at b
    exact ⟨_, ep.2.symm, b⟩

omit [Setup] in
lemma uniform_ceiling {Y : Type} (p : Hy (Y → Prop)) (f : Hy (Y → ℝ))
    (h : ∀ y : Hy Y, Ev (p y) → f y ≲ 1) :
    ∃ C : ℝ, 0 < C ∧ Ev (∀ y, p y → f y < C) := by
  obtain ⟨n, hn⟩ := uniformize (fun n y => p y → f y < n)
    (.of_forall fun _ _ _ hmn hm hy => (hm hy).trans_le (Nat.cast_le.mpr hmn))
    (by
      intro y
      by_cases hy : Ev (p y)
      · obtain ⟨b, hb⟩ := bound_one_iff.mp (h y hy)
        obtain ⟨n, hn⟩ := exists_nat_gt b
        exact ⟨n, hb.mono fun hi _ => (le_abs_self _).trans_lt (hi.trans_lt hn)⟩
      · exact ⟨0, ev_imp.mpr fun hh => (hy hh).elim⟩)
  exact ⟨n+1, by positivity, hn.mono fun hi y hy => (hi y hy).trans (lt_add_one _)⟩

variable [Ready] [Pick]

lemma rayLip (s : Bool) (ha : a < c) (hc : c ≤ r) :
    ∃ C : ℝ≥0, ∃ d > 0, Ev (RayLip s a c C d) := by
  obtain ⟨b, _, hf⟩ := uniform_ceiling (fun z => z ∈ slab ∩ disc r)
    (fun z => ‖fderiv ℝ (chart s) z‖) fun _ hz =>
      Budget.bound_base.mp ((chart_season s hz).jet.fderiv (k := 19)).val
  obtain ⟨b', bp, hi⟩ := uniform_ceiling
    (fun q : V 4 × V 4 => OnRay s q.1 q.2 ∧ q.1 ∈ slab)
    (fun q => ‖fderiv ℝ (liftRay s q.2) q.1‖) fun q hq => by
      have h : RayPt s q.1 q.2 := ⟨(ev_and.mp hq).1, (ev_and.mp hq).2⟩
      simpa only [fderiv_sub_const] using
        Budget.bound_base.mp (h.lift_season.jet.fderiv (k := 19)).val
  have cp := bp.trans_le (le_max_right b b')
  refine ⟨⟨max b b', cp.le⟩, _, div_pos (sub_pos.mpr ha) cp, ?_⟩
  filter_upwards [loaded, hf, hi] with _ L hf hi
  exact rayLip_aux L ha hc _ cp (fun z hz => (hf z hz).trans_le (le_max_left ..))
    fun x hx z h => (hi (x, z) ⟨h, hx⟩).trans_le (le_max_right ..)

lemma chart_lip (s : Bool) :
    ∃ C, Ev (LipschitzOnWith C (chart s) (slab ∩ disc r)) := by
  obtain ⟨C, d, _, h⟩ := rayLip s Setup.r_pos le_rfl
  exact ⟨C, h.mono fun hi => hi.fwd⟩

lemma chart_dist (s : Bool) (hz : Ev (z ∈ slab ∩ disc r))
    (hz' : Ev (z' ∈ slab ∩ disc r)) :
    dist (chart s z) (chart s z') ≲ dist z z' := by
  obtain ⟨C, h⟩ := chart_lip s
  refine .of_at C ?_
  filter_upwards [h, hz, hz'] with _ h hz hz'
  rw [abs_of_nonneg dist_nonneg, abs_of_nonneg dist_nonneg]
  exact h.dist_le_mul _ hz _ hz'

lemma RayPt.near (h : RayPt s x z) (ha : a < r) (hz : Ev (z ∈ disc a))
    {y : Hy (V 4)} (hy : Ev (y ∈ slab)) (hd : dist y x ≺ 1) :
    ∃ v : Hy (V 4), RayPt s y v ∧ dist v z ≲ dist y x := by
  obtain ⟨C, d, dp, lip⟩ := rayLip s ha le_rfl
  have e : Ev (∃ v, OnRay s y v ∧ dist v z ≤ C * dist y x) := by
    filter_upwards [h.onRay, h.slabZ, hz, hy, lip, hd.lt_mul dp] with _ h hz' hz hy lip hd
    rw [abs_one, mul_one, abs_of_nonneg dist_nonneg] at hd
    obtain ⟨k, e⟩ := h.tile
    rw [e] at hd ⊢
    obtain ⟨v, hv, ee, b⟩ := lip.inv ⟨hz'.1, hz⟩ hy hd
    exact ⟨v, ⟨hv, k, ee⟩, b⟩
  obtain ⟨v, hv⟩ := ev_exists.mp e
  obtain ⟨hv, b⟩ := ev_and.mp hv
  exact ⟨v, ⟨hv, hy⟩, .of_at C (b.mono fun bi => by
    rw [abs_of_nonneg dist_nonneg, abs_of_nonneg dist_nonneg]
    exact bi)⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tube
