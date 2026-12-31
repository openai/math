module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.WStable.Vane
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.WStable.Skiff.PoseRig
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.AFWeave
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.AFEdgeCLog

/-!
# Still deck

Pose stability in the axially symmetric, horizontal sector
(ADS hstable, zero harmonic). Also pairwise chamber forces.

Strategy:

* For distinct chambers, vary position and radius independently
  on each ruling. `Jib.error` (application of Weave) lets us
  differentiate the leading two-packet interaction rule in *both*
  motions. Match the derivatives with the action on packets;
  obtain mixed stiffnesses, forces, and excitation estimates. In
  this computation we are keeping the **action** normalization as
  the packet moves; the energy scales.
* Reconstruct the remaining chamber interactions by the Ward
  identities for total translation and total dilation. Dilation
  is slightly less trivial: global row gives the external level
  minus the scaling charge (σ), against energy variation.
* Thus we obtain all stiffnesses needed in the two-motion
  chart, as well as small coupling with the transverse sector.
  No computation of interactions between opposed rulings needed in
  the reconstruction.
* Compare limiting energy/signature with the zero-harmonic test of
  StackLimit, using large phase columns for the extra rows. Apply Level.

And some reuse in the next chart, including
`Jib.force_shadow`, `Rib.moor`, `Still.tax_bill`, `close_shadow`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.WStable.Skiff

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc Pack Mem WGeo Fan Ward
open scoped ComplexConjugate
open WGeo.Pose (major minor)
open scoped Gen

open scoped ZoomCalc.FPrice

-- Internal; same ambient toolkit throughout.

set_option linter.unusedSectionVars false

variable [Request] [Design] [Book] [Block] [Loom] [Through] [WGeo.Prime] [Rotor]
  [Preset] [UniformPair] [MastKit]

open Deck

namespace Jib

open WGeo.Prime (pose)
open Mem.Sideband (Fit)

-- side and choice of motion

structure Sail where
  i : Side
  q : Rib still

namespace Sail
variable (s : Sail)

/-- Unit time and scale velocities. -/
def v : K :=
  match s.q with
  | .T => 1
  | .D => 0

def d : K :=
  match s.q with
  | .T => 0
  | .D => 1

def a (t : K) := 1 + t * s.d
def offset := s.v - s.d * pose.T s.i.1
def time (t : K) := pose.T s.i.1 + t*s.v
def spin (t : K) := s.a t * Pose.beta s.i
def line (t : K) : Line := ⟨1, s.time t, s.spin t⟩
def rate (t : K) := Pose.f s.i / s.a t
def bowl (t : K) : Bowl := ⟨s.time t, s.spin t, fun _ => s.rate t⟩
def stamp (_ : K) := g s.i 0
def channel (t : K) :=
  ((row s.i 0).dilate (s.a t)).shift (t*s.offset)

/-- Packet in motion. -/
def wave (t : K) (x : Screen) :=
  rshift (t*s.offset) (rdil (s.a t) (packet s.i 0 true x))

@[simp] lemma a_zero : s.a 0 = 1 := by simp [a]
@[simp] lemma time_zero : s.time 0 = pose.T s.i.1 := by simp [time]
@[simp] lemma spin_zero : s.spin 0 = Pose.beta s.i := by simp [spin]
@[simp] lemma rate_zero : s.rate 0 = Pose.f s.i := by simp [rate]
@[simp] lemma wave_zero (x) : s.wave 0 x = packet s.i 0 true x := by
  rw [wave, zero_mul, a_zero, rdil_one, rshift_zero]

@[scoped fprice] lemma v_price : Price 0 s.v := by
  unfold v; cases s.q <;> dsimp <;> fprice
@[scoped fprice] lemma d_price : Price 0 s.d := by
  unfold d; cases s.q <;> dsimp <;> fprice
@[scoped fprice] lemma offset_price : Price 0 s.offset := by unfold offset; fprice

lemma slide_time (t) :
    s.time t = s.a t * (Fan.line s.i).τ + t * s.offset := by
  dsimp [time, a, Fan.line, offset]
  ring

lemma relocate (t) :
    (Fan.line s.i).relocate 1 (s.a t) (t*s.offset) = s.line t :=
  Line.ext (one_mul _) (s.slide_time t).symm rfl

lemma stamp_rate (t ψ) :
    s.stamp ψ / (s.line t).β = s.rate t := by
  rw [stamp, g_zero]
  change _ / (s.a _ * Pose.beta s.i) = _
  rw [mul_comm (s.a _), mul_div_mul_left _ _ (beta_cost s.i).ne_zero]; rfl

variable {t : K} (ht : t ∈ delta)
include ht

lemma a_small : Shadows (s.a t) 1 := by
  have e : High 0 (t*s.d) := zero_add (0 : ℝ) ▸ (mem_delta.mp ht).mul_price s.d_price
  simpa only [a, add_zero] using (Shadows.one.add e.shadows)

lemma a_price : ExactPrice 0 (s.a t) := (s.a_small ht).exactPrice one_ne_zero
lemma a_pos : 0 < s.a t := (s.a_small ht).pos zero_lt_one

lemma shifted : Price 0 (t*s.offset) := by fprice [mem_delta.mp ht]

lemma rate_price : ExactPrice 0 (s.rate t) :=
  sub_zero (0 : ℝ) ▸ (f_cost _).div (s.a_price ht)
lemma rate_pos : 0 < s.rate t := div_pos ((f0_zero _) ▸ f0_pos _ .zero) (s.a_pos ht)
lemma time_drift : High 0 (s.time t - pose.T s.i.1) := by
  rw [time, add_sub_cancel_left]
  exact zero_add (0 : ℝ) ▸ (mem_delta.mp ht).mul_price s.v_price

lemma valid : (s.line t).Valid where
  time := by
    change Price _ (s.time t); unfold time; fprice [mem_delta.mp ht]
  radius := zero_add (0 : ℝ) ▸ (s.a_price ht).mul (beta_cost _)

/-- The stamp is fixed; `rate` varies under dilation. -/
lemma tuned :
    Tuned (s.channel t) pitch pitch pitch plume (s.line t) s.stamp := by
  have h := fan_tuned s.i .zero
  refine { h with
    row := (h.row.dilate (s.a_pos ht) (s.a_price ht)).shift (s.shifted ht)
    valid := s.valid ht
    time := ?_
    freq := ?_
    closeF := ?_ }
  · exact (s.slide_time t).trans (by rw [add_comm, h.time]; rfl)
  · exact sub_zero (-2 * pitch) ▸ h.freq.div (s.a_price ht)
  · intro ψ
    have e : (s.line t).β * (s.channel t).F ψ = (Fan.line s.i).β * (row s.i 0).F ψ := by
      dsimp [line, spin, channel, RayRow.shift, RayRow.dilate, Fan.line]
      field_simp [(s.a_price ht).ne_zero]
    rw [e]
    exact h.closeF ψ

lemma mild : MildStamp pitch 0 plume (s.line t) s.stamp where
  valid := s.valid ht
  ribbon := by rw [add_zero]; exact (s.tuned ht).ribbon
  wind := (s.tuned ht).wind
  lip ψ := by
    unfold stamp
    rw [(HasDifZ.const (g s.i 0) : HasDifZ s.stamp ψ 1 0).difZ]; exact Price.zero
  freq ψ := by
    rw [s.stamp_rate]
    exact ⟨s.rate_pos ht, by rw [neg_zero]; exact (s.rate_price ht).price, (s.rate_price ht).low⟩

variable {x y : Screen}

lemma tube (hx : Band 0 x) : Tube pitch (s.channel t) (s.wave t x) :=
  ((packet_tube _ .zero hx true).rdil (bandRow _ .zero) (s.a_pos ht) (s.a_price ht)).rshift
    ((bandRow _ .zero).dilate (s.a_pos ht) (s.a_price ht)) _

lemma soft (hx : Band 0 x) : SoftZ (s.wave t x) := (s.tube ht hx).ess.1

omit ht

def patch (x : Screen) (j : Fin 2) : Screen :=
  half • pairHel true (enter s.i 0 x) j

lemma cut (hx : Band 0 x) (j) : CutWeb pitch pitch pitch (fun _ => s.patch x j) := by
  have e := cut_page (band_pairHel (enter_band s.i .zero hx) true j)
  rw [add_zero] at e; exact e

lemma cost (hx : Price 0 x) (j) : Price 0 (s.patch x j) := by
  unfold patch pairHel
  have p : Price 0 (enter s.i 0 x) := enter_price s.i .zero hx
  fin_cases j
  · simp; fprice [p]
  · have q : Price 0 (enter s.i 0 x ∘ yflip) := fun y => p _
    simp; fprice [q]

include ht

lemma render (hx : Band 0 x) :
    s.wave t x = (s.line t).render plume (fun _ => s.stamp) (fun j _ => s.patch x j) := by
  have e : (s.line t).recover plume (fun _ => s.stamp) (s.wave t x) =
      fun j _ => s.patch x j := by
    funext j
    have ho := fan_tuned s.i .zero
    have g := Kinematics.relocate ho j 1 (t*s.offset) (s.a_pos ht)
      (packet_tube _ .zero hx true)
    rw [s.relocate, rspin_one] at g
    refine g.trans ?_
    have h := enter_band s.i .zero hx
    rw [packet_wrap, wrap_hat _ .zero h]
    exact hat_seated ho h true j
  rw [← e]
  exact (Kinematics.render_recover (fun _ => s.tuned ht) (s.tube ht hx)).symm

omit ht

lemma patch_sum (hx : Band 0 x) (hy : Band 0 y) :
    ∑ j, kip2 (s.patch x j) (s.patch y j) = kip2 x y := by
  have e : kip2 (s.wave 0 x) (s.wave 0 y) = ↑plank * kip2 x y := by
    simpa only [wave_zero] using packet_kip s.i .zero hx hy true
  rw [s.render zero_mem_delta hx, s.render zero_mem_delta hy,
    Kinematics.render_kip2 (fun _ => s.tuned zero_mem_delta) (s.cut hx) (s.cut hy),
    KC.smul_def] at e
  simp only [circleZ_const] at e
  exact mul_left_cancel₀ plank_cost.ofK.ne_zero e

def leaf (t : K) (x : Screen) (a : Fin 2) : Leaf :=
  ⟨s.line t, a, s.stamp, fun _ => s.patch x a⟩

def wing (t : K) (x y : Screen) (a b : Fin 2) : Wing :=
  ⟨s.line t, s.stamp, a, b, fun _ => s.patch x a, fun _ => s.patch y b⟩

include ht

lemma leaf_easy (hx : Fit x) (a) : (s.leaf t x a).Easy pitch 0 plume where
  carrier := s.mild ht
  web := by
    have h := s.cut hx.band a
    unfold CutWeb at h
    rw [sub_self, show pitch + pitch - 2 * pitch = 0 by ring] at h
    rw [add_zero]; exact h
  amp := by rw [neg_zero]; exact fun _ => s.cost hx.price a

lemma easy (hx : Fit x) (hy : Fit y) (a b) :
    (s.wing t x y a b).Easy pitch 0 plume :=
  ⟨s.leaf_easy ht hx a, s.leaf_easy ht hy b⟩

lemma wave_sum (hx : Band 0 x) :
    s.wave t x = ∑ a, (s.leaf t x a).packet plume :=
  s.render ht hx

omit ht

lemma wing_bowl (t x y a b) : (s.wing t x y a b).bowl = s.bowl t :=
  Bowl.ext rfl rfl (funext (s.stamp_rate t))

lemma patch_soft (hx : Band 0 x) (j) : SoftZ (s.patch x j) :=
  ((band_pairHel (enter_band s.i .zero hx) true j).const_smul half).softZ

include ht in
lemma std (hx : Band 0 x) (hy : Band 0 y) (a b ψ) :
    kip2 ((s.bowl t).std (s.wing t x y a b).v ψ) ((s.bowl t).std (s.wing t x y a b).u ψ) =
    ↑(s.rate t) * kip2 (s.patch y b) (s.patch x a) := by
  have ne : (s.bowl t).D ψ ≠ 0 := (K.sqrt_pos.mpr (mul_pos
    (abs_pos.mpr (s.valid ht).radius.ne_zero) (s.rate_pos ht))).ne'
  unfold Bowl.std
  rw [kipK_left, kipK_right, ← mul_assoc, ← KC.ofK_mul]
  dsimp only [bowl, wing] at ne ⊢
  rw [QuadTheory.kip2_qDil (s.patch_soft hy b) (s.patch_soft hx a) ne, ← sq,
    K.sq_sqrt (s.rate_pos ht).le]

lemma glide {f : K → K} (hf : Arc f) (h : Set.MapsTo f delta delta) (x a) :
    Glides (floss 0) (fun t => s.leaf (f t) x a) := by
  rw [floss, mul_zero]
  refine ⟨⟨⟨.const 1, ?_, ?_⟩, fun _ _ => rfl, .const _, .const _⟩,
    fun t ht => ?_, fun t ht => ?_, fun t ht => ?_, fun t ht => ?_, fun t ht ψ => ?_⟩
  · exact (Arc.const _).add (hf.mul (.const s.v))
  · exact ((Arc.const 1).add (hf.mul (.const s.d))).mul (.const _)
  · dsimp [line, leaf]; rw [sub_self]; exact Price.zero
  · exact (s.valid (h ht)).time.sub (s.valid (h zero_mem_delta)).time
  · exact (s.valid (h ht)).radius.price.sub (s.valid (h zero_mem_delta)).radius.price
  · dsimp [leaf]; rw [sub_self]; exact Price.zero
  · dsimp [leaf]; rw [sub_self, show difZ (0 : K → K) ψ 1 = 0 from (HasDifZ.const 0).difZ]
    exact Price.zero

end Sail

/-! ## Through a mixed derivative -/

abbrev Square := K × K
abbrev box : Set Square := disc 0 0

lemma box_mem {z} : z ∈ box ↔ z.1 ∈ delta ∧ z.2 ∈ delta := by
  simp [box, disc_prod, mem_disc, mem_delta]

structure Error (F : Square → KC) : Prop where
  hol : Hol F box
  cost (z) : z ∈ box → Price pitch (F z)

namespace Error

variable {F G : Square → KC}

lemma congr (h : Error F) (e : Set.EqOn F G box) : Error G where
  hol := h.hol.congr e
  cost z hz := e hz ▸ h.cost z hz

lemma sum {ι : Type} [Fintype ι] {f : ι → Square → KC} (h : ∀ i, Error (f i)) :
    Error (fun z => ∑ i, f i z) where
  hol := .sum fun i _ => (h i).hol
  cost z hz := Price.sum fun i _ => (h i).cost z hz

def turn (F : Square → KC) (z : Square) : KC := difZ F z (1, 0)

lemma move (h : Error F) : Error (turn F) where
  hol := h.hol.hol_difZ_const (.disc ..) _
  cost z hz := by
    have p : Price 0 ((1, 0) : Square) := by fprice
    have e := h.hol.price_difZ_disc h.cost hz p
    rw [add_zero, sub_zero] at e; exact e

lemma box_right {t} (ht : t ∈ delta) : (0, t) ∈ box :=
  box_mem.mpr ⟨zero_mem_delta, ht⟩

lemma derive (h : Error F) {t} (ht : t ∈ delta) :
    HasDifZ (fun s => F (s, t)) 0 1 (turn F (0, t)) :=
  ArcTheory.hasDifZ_comp (g := F) (f := fun s => (s, t)) (x := 0) (v := 1) (a := (1, 0))
    (h.hol.at_disc (box_right ht)) (HasDifZ.id.pair (.const t))

lemma first (h : Error F) {c}
    (d : HasDifZ (fun s => F (s, 0)) 0 1 c) : Price pitch c := by
  have de := h.derive zero_mem_delta
  rw [d.uniq de]
  exact h.move.cost _ (box_right zero_mem_delta)

lemma mixed (h : Error F) {c} (d : K → KC)
    (g : ∀ t ∈ delta, HasDifZ (fun s => F (s, t)) 0 1 (d t))
    (dg : HasDifZ d 0 1 c) : Price pitch c := by
  have e (t : K) (ht : t ∈ delta) : turn F (0, t) = d t := by
    exact (h.derive ht).uniq (g t ht)
  have arc : Arc d :=
    (h.move.hol ((Arc.const 0).pair .id) (fun _ ht => box_right ht)).congr e
  have p (t) (ht : t ∈ delta) : Price pitch (d t) :=
    e t ht ▸ h.move.cost _ (box_right ht)
  have a := arc.price_difZ p zero_mem_delta Price.one
  rwa [dg.difZ, add_zero] at a

end Error

def Toll (t r : K) : K :=
  -(K.log (t^2+r^2))/2 + t^2/(t^2+r^2) + (K.log 2 - 1)

def Toll.legs (s t : Sail) (z : Square) :=
  Toll (s.time z.1 - t.time z.2) (s.spin z.1 + t.spin z.2)

variable {s t : Sail} (h : s.i.1 ≠ t.i.1)

include h

lemma lag_gap {z} (hz : z ∈ box) : ExactPrice 0 (s.time z.1 - t.time z.2) := by
  obtain ⟨a, b⟩ := box_mem.mp hz
  have e := (gap_cost h).add ((s.time_drift a).sub (t.time_drift b))
  convert e using 1; ring

lemma no_opp {z} (hz : z ∈ box) : ¬ (s.bowl z.1).Opp (t.bowl z.2) :=
  fun e => (lag_gap h hz).ne_zero (sub_eq_zero.mpr e.1)

omit h

lemma flatMean_eq {a b : Bowl} (n : ¬ a.Opp b) :
    flatMean plume a b = Toll (a.τ-b.τ) (a.β+b.β) := by
  have e : (a.τ-b.τ)^2 + (a.β+b.β)^2 = (a.span b)^2 := by
    unfold Bowl.span
    rw [add_comm, K.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))]
  rw [flatMean, ite_eq_right n, Toll, e, K.log_pow, div_pow]
  push_cast
  ring

lemma stitch : Margin pitch 0 plume where
  pos := plume_pos
  price := plume_cost
  nonneg := le_rfl
  small := by rw [mul_zero]; exact pitch_pos
  margin := by rw [floss, mul_zero, mul_zero]; exact pitch_pos

variable [WeaveTheory] [CLogTheory]

lemma folded {f : Square → Fold}
    (easy : ∀ z ∈ box, (f z).Easy pitch 0 plume)
    (sails : ∀ g, Arc g → Set.MapsTo g delta box → Fold.Motion (f ∘ g) (floss 0))
    (m : Prop) [Decidable m] (aligned : ∀ z, (f z).Match ↔ m) :
    Error (fun z => (f z).cut .flat plume -
      if m then (f z).table .flat plume else 0) where
  hol := by
    intro g a b
    obtain ⟨x, y⟩ := (WeaveTheory.woven stitch .flat).arc
      (fun u hu => easy _ (b hu)) (sails g a b)
    by_cases e : m
    · simp only [e, ↓reduceIte]; exact x.sub y
    simp only [e, ↓reduceIte, sub_zero]
    exact x
  cost z hz := by
    let w := WeaveTheory.woven stitch .flat
    split
    · rename_i e
      have a := (w.prices (easy _ hz) ((aligned z).mpr e)).2.value.1
      simpa only [floss, mul_zero, sub_zero] using a
    · rename_i e
      rw [sub_zero]
      exact (w.flip (easy _ hz) (mt (aligned z).mp e)).1.mono
        (by rw [floss, mul_zero, sub_zero]; linarith only [pitch_pos])

def array (s t : Sail) (x y u v : Screen) (a b c d : Fin 2) (z : Square) : Fold :=
  ⟨s.wing z.1 x y a c, t.wing z.2 u v b d⟩

def stampCost (s t : Sail) (z : Square) :=
  Toll.legs s t z * s.rate z.1 * t.rate z.2

variable {x y u v : Screen}
include h

lemma table {z} (hz : z ∈ box)
    (hx : Band 0 x) (hy : Band 0 y) (hu : Band 0 u) (hv : Band 0 v) (a b c d) :
    (array s t x y u v a b c d z).table .flat plume =
      ↑(stampCost s t z) *
        kip2 (s.patch y c) (s.patch x a) *
        kip2 (t.patch v d) (t.patch u b) := by
  dsimp only [Fold.table, array]
  rw [Sail.wing_bowl, Sail.wing_bowl]
  obtain ⟨p, q⟩ := box_mem.mp hz
  unfold flatEntry flatRate stdM
  simp only [ite_eq_right (no_opp h hz), sub_zero,
    t.std q hu hv, flatDelay_const, kip2_smul_right, s.std p hx hy,
    circleZ_const, KC.smul_def, flatMean_eq (no_opp h hz)]
  simp only [stampCost, Toll.legs, Sail.bowl, KC.ofK_mul]
  ring

lemma error_bit (hx : Fit x) (hy : Fit y) (hu : Fit u) (hv : Fit v)
    (a b c d) :
    Error (fun z =>
      afO 0 ((s.leaf z.1 x a).packet plume) ((t.leaf z.2 u b).packet plume)
        ((s.leaf z.1 y c).packet plume) ((t.leaf z.2 v d).packet plume) -
      if a = c ∧ b = d then
        ↑(stampCost s t z) * kip2 (s.patch y c) (s.patch x a) * kip2 (t.patch v d) (t.patch u b)
      else 0) := by
  refine Error.congr (folded (f := array s t x y u v a b c d) ?_ ?_ (a = c ∧ b = d)
    (fun _ => Iff.rfl)) ?_
  · intro z hz
    exact ⟨⟨rfl, Or.inr (Or.inr (lag_gap h hz))⟩,
      s.easy (box_mem.mp hz).1 hx hy .., t.easy (box_mem.mp hz).2 hu hv ..⟩
  · intro g ag hg
    have f (x a) := s.glide ag.fst (fun _ hz => (box_mem.mp (hg hz)).1) x a
    have r (x b) := t.glide ag.snd (fun _ hz => (box_mem.mp (hg hz)).2) x b
    exact ⟨f x a, f y c, r u b, r v d,
      Or.inr (Or.inr (Or.inl (fun _ _ _ => ⟨rfl, rfl, rfl⟩)))⟩
  · intro z hz
    dsimp only
    rw [table h hz hx.band hy.band hu.band hv.band]
    rfl

-- Same simple `afO_sum` argument as in WGeo/Primary/Fees;
-- not importing the proof side.

omit h [WeaveTheory] [CLogTheory] in
lemma afO_sum (a b d f : Fin 2 → Rad) :
    afO 0 (∑ i, a i) (∑ i, b i) (∑ i, d i) (∑ i, f i) =
    ∑ j, ∑ j', ∑ k, ∑ k', afO 0 (a j) (b j') (d k) (f k') := by
  have A (b d f) : afO 0 (∑ i, a i) b d f = ∑ i, afO 0 (a i) b d f := by
    simp only [Fin.sum_univ_two, afO, afOrder_add_fst, kip2_add_right]
  have B (a d f) : afO 0 a (∑ i, b i) d f = ∑ i, afO 0 a (b i) d f := by
    simp only [Fin.sum_univ_two, afO, afOrder_add_snd, kip2_add_right]
  have D (a b f) : afO 0 a b (∑ i, d i) f = ∑ i, afO 0 a b (d i) f := kip2_sum_left ..
  have F (a b d) : afO 0 a b d (∑ i, f i) = ∑ i, afO 0 a b d (f i) := by
    simp only [Fin.sum_univ_two, afO, afOrder_add_thd, kip2_add_right]
  rw [A]
  simp_rw [B, D, F]

/-- Independent motions with all four slots free. The leading term only
sees the two overlaps. The `hol` conclusion for the difference lets us
differentiate this price estimate. -/
theorem error (hx : Fit x) (hy : Fit y) (hu : Fit u) (hv : Fit v) :
    Error (fun z => afO 0 (s.wave z.1 x) (t.wave z.2 u) (s.wave z.1 y) (t.wave z.2 v)
      - ↑(stampCost s t z) * kip2 y x * kip2 v u) := by
  refine Error.congr (.sum (fun a => .sum (fun b => .sum (fun c =>
    .sum (error_bit h hx hy hu hv a b c))))) ?_
  intro z hz
  dsimp only
  obtain ⟨l, r⟩ := box_mem.mp hz
  rw [s.wave_sum l hx.band, s.wave_sum l hy.band,
    t.wave_sum r hu.band, t.wave_sum r hv.band,
    afO_sum]
  simp only [Finset.sum_sub_distrib]
  congr 1
  simp only [ite_and, Finset.sum_ite_irrel, Finset.sum_const_zero, Fintype.sum_ite_eq,
    ← Finset.mul_sum, ← Finset.sum_mul,
    s.patch_sum hy.band hx.band, t.patch_sum hv.band hu.band]

omit h

/-! ## Actual derivatives

The whole paths needn't be arcs of radiation. To compute the
derivatives we can use *short* paths.
-/

lemma cst (a : K) : HasDifZ (fun _ : K => a) 0 1 0 := .const _
lemma arg : HasDifZ (fun t : K => t) 0 1 1 := .id

namespace Sail
variable (s : Sail)

def arcX (t) := s.wave t (stock s.i)
def Y := motion s.i s.q.gen

@[simp] lemma arc_zero : s.arcX 0 = X s.i := by rw [arcX, wave_zero, stock_packet]

lemma nice {t} (ht : t ∈ delta) (hx : Band 0 x) :
    RadNice (s.wave t x) :=
  ⟨_, (s.tube ht hx).rad (s.tuned ht).row⟩

lemma arc_nice {t} (ht : t ∈ delta) : RadNice (s.arcX t) :=
  s.nice ht (stock_band s.i)

lemma Y_nice : RadNice s.Y := motion_nice ..

lemma Y_eq : s.Y = s.offset • aft (X s.i) + s.d • dilate (X s.i) := by
  rcases s with ⟨i, q⟩; cases q <;>
    simp [Y, motion, Rib.gen, Gen.go, offset, d, v, Fan.line, sub_eq_add_neg, add_comm]

lemma derive : Drift s.arcX 1 s.Y := by
  intro p
  rw [Y_eq]
  have g : HasDifZ (fun t => rdil (s.a t) (X s.i) p) 0 1
      (s.d • dilate (X s.i) p) := by
    apply (((MomentTheory.hasDifZ_rdil (Xsoft s.i)).apply p).dir_smul s.d).congr_line
    exact Filter.Eventually.of_forall (by intro t; simp [a])
  have f : HasDifZ (fun t => t*s.offset*erg p) 0 1 (s.offset*erg p) :=
    ((arg.mul (cst s.offset)).mul (cst (erg p))).congr_value (by simp)
  simp only [arcX, wave, stock_packet]
  refine (f.phase.smul' g).congr_value ?_
  rw [Pi.add_apply, Pi.smul_apply, Pi.smul_apply, aft_at,
    zero_mul, zero_mul, KC.phase_zero, a_zero, rdil_one, one_smul, one_mul,
    KC.ofK_mul, mul_left_comm, mul_smul, ← KC.algebraMap_apply,
    IsScalarTower.algebraMap_smul]

lemma short_high {t} (ht : t ∈ delta) : High (2*pitch) (t*plank) :=
  zero_add (2*pitch) ▸ (mem_delta.mp ht).mul_price plank_cost.price

lemma short {t} (ht : t ∈ delta) : t*plank ∈ delta :=
  mem_delta.mpr ((short_high ht).mono (by linarith only [pitch_pos]))

lemma spread {t} (ht : t ∈ delta) : Band pitch (rdil (s.a t) (X s.i)) :=
  (((hullTube (FanTheory.fit_X s.i)).rdil (bandRow _ .zero)
    (s.a_pos ht) (s.a_price ht)).rad
    ((bandRow _ .zero).dilate (s.a_pos ht) (s.a_price ht))).band

def path (t) := s.arcX (t*plank)

lemma slides : Slide s.path := by
  refine ⟨?_, fun _ ht => (s.arc_nice (short ht)).ess.1⟩
  unfold path arcX wave
  rw [stock_packet]
  have b := ((hullTube (FanTheory.fit_X s.i)).rad (bandRow _ .zero)).band
  have g : Arc (fun t => rdil (s.a (t*plank)) (X s.i)) := by
    refine TubeTheory.arc_rdil pitch_pos.le (fun _ _ => b) ?_ ?_
      ((Arc.const 1).add ((Arc.id.mul (.const plank)).mul (.const s.d))) (.const _)
    · rw [zero_mul, a_zero]; exact zero_lt_one
    · intro t ht
      rw [zero_mul, a_zero, div_one, a, add_sub_cancel_left]
      exact add_zero (2*pitch) ▸ (short_high ht).mul_price s.d_price
  refine TubeTheory.arc_rshift (fun _ ht => s.spread (short ht)) ?_
    ((Arc.id.mul (.const plank)).mul (.const s.offset)) g
  intro t ht
  rw [zero_mul, zero_mul, sub_zero]
  exact add_zero (2*pitch) ▸ (short_high ht).mul_price s.offset_price

@[simp] lemma path_zero : s.path 0 = X s.i := by rw [path, zero_mul, arc_zero]

lemma path_drift : Drift s.path plank⁻¹ s.Y := by
  intro p
  refine (s.derive p).congr_line (Filter.Eventually.of_forall fun t => ?_)
  rw [path, zero_add, zero_add, smul_eq_mul, mul_one, smul_eq_mul,
    inv_mul_cancel_right₀ plank_cost.ne_zero]

/-- Derivative in the first pair (ket and bra). -/
def pass (y z) :=
  afO 0 s.Y y (X s.i) z + afO 0 (X s.i) y s.Y z

lemma pass_has {y z : Rad} (hy : RadNice y) (hz : RadNice z) :
    HasDifZ (fun t => afO 0 (s.arcX t) y (s.arcX t) z) 0 1 (s.pass y z) := by
  have yc : Slide (fun _ => y) := ⟨.const _, fun _ _ => hy.ess.1⟩
  have zc : Slide (fun _ => z) := ⟨.const _, fun _ _ => hz.ess.1⟩
  have dr (x : Rad) : Drift (fun _ => x) plank⁻¹ 0 := fun p => .const (x p)
  have dm := af_drift s.slides yc zc s.path_drift (dr y) (dr z) 0
  have may : afOrder 0 (s.path 0) 0 z = 0 := by
    simpa using af_sm2 0 0 (s.path 0) z z
  have maz : afOrder 0 (s.path 0) y 0 = 0 := by
    simpa using af_sm3 0 0 (s.path 0) y z
  rw [may, maz, add_zero, add_zero] at dm
  have f := KIPTheory.hasDifZ_kip2_arc s.slides.smooth (af_slides s.slides yc zc 0)
    (fun _ ht => (s.slides.soft _ ht).integrableZ)
    (fun _ ht => (afOrder_laws.ess (s.arc_nice (short ht)) hy hz.ess.1 0).1.integrableZ)
    zero_mem_delta plank⁻¹
  rw [funext (fun p => (s.path_drift p).difZ), funext (fun p => (dm p).difZ),
    path_zero, add_comm] at f
  apply f.congr_line
  exact Filter.Eventually.of_forall fun t => by
    rw [path, zero_add, zero_add, smul_eq_mul, smul_eq_mul, mul_one,
      inv_mul_cancel_right₀ plank_cost.ne_zero]; rfl

end Sail

lemma pass_swap (s : Sail) {y z : Rad} (hy : SoftZ y) (hz : SoftZ z) :
    s.pass y z =
      afO 0 y s.Y z (X s.i) + afO 0 y (X s.i) z s.Y := by
  rw [Sail.pass, afO_swap s.Y_nice.ess.1 hy (Xsoft _) hz,
    afO_swap (Xsoft _) hy s.Y_nice.ess.1 hz]

lemma pass_twice (s t : Sail) :
    HasDifZ (fun v => s.pass (t.arcX v) (t.arcX v)) 0 1
      (twine 0 (X t.i) t.Y t.Y (X s.i) s.Y s.Y) := by
  refine (((t.pass_has s.Y_nice (Xnice s.i)).add (t.pass_has (Xnice s.i) s.Y_nice)).congr_value
    ?_).congr ?_
  · rw [twine, Sail.pass, Sail.pass, add_add_add_comm]
  · exact (WideZ.delta.near zero_mem_delta).mono fun v hv =>
      (pass_swap s (t.arc_nice hv).ess.1 (t.arc_nice hv).ess.1).symm

/-! ## Classical calculation -/

namespace Toll

-- `Toll = F + log 2 − 1`, pull and turn are its negative time
-- derivative and (positive sign convention) radial derivative.

def pull (t r : K) := t * (t^2-r^2) / (t^2+r^2)^2
def turn (t r : K) := -r * (3*t^2+r^2) / (t^2+r^2)^2
def pullT (t r : K) := (6*t^2*r^2-t^4-r^4) / (t^2+r^2)^3
def pullR (t r : K) := -2*r*t*(3*t^2-r^2) / (t^2+r^2)^3
def turnR (t r : K) := (-3*t^4+6*t^2*r^2+r^4) / (t^2+r^2)^3

variable {f g : K → K} {b c : K}
  (hf : HasDifZ f 0 1 b) (hg : HasDifZ g 0 1 c)
  (ne : f 0 ^ 2 + g 0 ^ 2 ≠ 0)
include hf hg ne

lemma derive : HasDifZ (fun t => Toll (f t) (g t)) 0 1
    (-pull (f 0) (g 0) * b + turn (f 0) (g 0) * c) := by
  have h := (hf.pow 2).add (hg.pow 2)
  refine ((((h.log ne).neg.div (cst 2) two_ne_zero).add
    ((hf.pow 2).div h ne)).add (cst _)).congr_value ?_
  unfold pull turn
  field_simp; ring

lemma derive_pull : HasDifZ (fun t => pull (f t) (g t)) 0 1
    (pullT (f 0) (g 0) * b + pullR (f 0) (g 0) * c) := by
  refine ((hf.mul ((hf.pow 2).sub (hg.pow 2))).div
    (((hf.pow 2).add (hg.pow 2)).pow 2) (pow_ne_zero _ ne)).congr_value ?_
  unfold pullT pullR
  field_simp; ring

lemma derive_turn : HasDifZ (fun t => turn (f t) (g t)) 0 1
    (-pullR (f 0) (g 0) * b + turnR (f 0) (g 0) * c) := by
  refine ((hg.neg.mul (((cst 3).mul (hf.pow 2)).add (hg.pow 2))).div
    (((hf.pow 2).add (hg.pow 2)).pow 2) (pow_ne_zero _ ne)).congr_value ?_
  unfold pullR turnR
  field_simp; ring

end Toll

open Toll

namespace Sail
variable (s : Sail)

lemma dt : HasDifZ s.time 0 1 s.v :=
  ((cst (pose.T s.i.1)).add (arg.mul (cst s.v))).congr_value (by simp)
lemma da : HasDifZ s.a 0 1 s.d :=
  ((cst 1).add (arg.mul (cst s.d))).congr_value (by simp)
lemma ds : HasDifZ s.spin 0 1 (s.d * Pose.beta s.i) :=
  (s.da.mul (cst _)).congr_value (by simp)
lemma dr : HasDifZ s.rate 0 1 (-s.d * Pose.f s.i) :=
  ((cst (Pose.f s.i)).div s.da (by simp)).congr_value (by rw [a_zero]; ring)

end Sail

def impulse (t r a : K) : Rib still → K
  | .T => - pull t r
  | .D => a * turn t r - Toll t r

def swing (t r a b : K) : Rib still → Rib still → K
  | .T, .T => pullT t r
  | .T, .D => pull t r - b * pullR t r
  | .D, .T => a * pullR t r - pull t r
  | .D, .D => Toll t r - (a+b) * turn t r + a*b * turnR t r

def first (s t : Sail) (u : K) :=
  impulse (s.time 0 - t.time u) (s.spin 0 + t.spin u) (Pose.beta s.i) s.q

def swingAt (i j : Side) :=
  swing (pose.T i.1 - pose.T j.1) (Pose.beta i + Pose.beta j) (Pose.beta i) (Pose.beta j)

include h

lemma distinct {u} (hu : u ∈ delta) :
    (s.time 0 - t.time u)^2 + (s.spin 0 + t.spin u)^2 ≠ 0 :=
  (add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero
    (lag_gap h (Error.box_right hu)).ne_zero) (sq_nonneg _)).ne'

lemma first_has {u} (hu : u ∈ delta) :
    HasDifZ (fun v => stampCost s t (v, u)) 0 1
      (first s t u * Pose.f s.i * t.rate u) := by
  have g := Toll.derive (s.dt.sub (cst (t.time u))) (s.ds.add (cst (t.spin u)))
    (distinct h hu)
  refine ((g.mul s.dr).mul (cst (t.rate u))).congr_value ?_
  rw [Sail.rate_zero]
  rcases s with ⟨i, q⟩; cases q <;> dsimp only [Sail.d, Sail.v, first, impulse] <;> ring

lemma swing_has :
    HasDifZ (fun u => first s t u) 0 1
      (swingAt s.i t.i s.q t.q + first s t 0 * t.d) := by
  have dx := (cst (s.time 0)).sub t.dt
  have dy := (cst (s.spin 0)).add t.ds
  have ne := distinct h zero_mem_delta
  rcases s with ⟨i, q⟩
  cases q
  case' T => refine (derive_pull dx dy ne).neg.congr_value ?_
  case' D =>
    refine (((cst (Pose.beta i)).mul (derive_turn dx dy ne)).sub
      (Toll.derive dx dy ne)).congr_value ?_
  all_goals
    rcases t with ⟨j, q⟩
    cases q <;>
      simp only [Sail.v, Sail.d, swingAt, first, swing, impulse, Sail.time_zero, Sail.spin_zero] <;>
      ring

lemma second_has :
    HasDifZ (fun u => first s t u * Pose.f s.i * t.rate u) 0 1
      (swingAt s.i t.i s.q t.q * Pose.f s.i * Pose.f t.i) :=
  (((swing_has h).mul (.const (Pose.f s.i))).mul t.dr).congr_value (by rw [Sail.rate_zero]; ring)

omit h

lemma has_charge {f : K → K} {b} (g : HasDifZ f 0 1 b) (x y : KC) :
    HasDifZ (fun u => ↑(f u) * x * y) 0 1 (↑b*x*y) := by
  have h : HasDifZ (fun u => (f u : KC)) 0 1 b := g.linear (Algebra.linearMap K KC)
  exact ((h.mul (.const x)).mul (.const y)).congr_value (by simp)

def wet (i : Side) := Pose.f i * gain i ^ 2

lemma charge_eq (s t : Sail) (c : K) :
    ↑(c * Pose.f s.i * Pose.f t.i) *
      kip2 (stock s.i) (stock s.i) * kip2 (stock t.i) (stock t.i) =
    (↑(wet s.i * wet t.i * c) : KC) := by
  rw [stock_kip, stock_kip, ← KC.ofK_mul, ← KC.ofK_mul]
  congr 1
  unfold wet
  ring

include h

lemma swing_cost : Price pitch
    (twine 0 (X t.i) t.Y t.Y (X s.i) s.Y s.Y -
     ↑(wet s.i * wet t.i * swingAt s.i t.i s.q t.q)) := by
  rw [← charge_eq]
  refine (error h (stock_fit s.i) (stock_fit s.i) (stock_fit t.i) (stock_fit t.i)).mixed _
    ?_ ((pass_twice s t).sub (has_charge (second_has h) _ _))
  exact fun v hv => (s.pass_has (t.arc_nice hv) (t.arc_nice hv)).sub
    (has_charge (first_has h hv) _ _)

lemma first_cost (hu : Fit u) (hv : Fit v) : Price pitch
    (s.pass (packet t.i 0 true u) (packet t.i 0 true v) -
      ↑(first s t 0 * Pose.f s.i * Pose.f t.i) *
        kip2 (stock s.i) (stock s.i) * kip2 v u) := by
  rw [← t.wave_zero, ← t.wave_zero, ← t.rate_zero]
  exact (error h (stock_fit s.i) (stock_fit s.i) hu hv).first
    ((s.pass_has (t.nice zero_mem_delta hu.band) (t.nice zero_mem_delta hv.band)).sub
      (has_charge (first_has h zero_mem_delta) _ _))

omit h

/-! ## Off-diagonal conclusions -/

variable {i j : Side}

theorem force (h : i.1 ≠ j.1) : Price pitch
    (push aft aft (direct 0 (X j)) (X i) (X i) -
     ↑(wet i * wet j * (-pull (pose.T i.1 - pose.T j.1) (Pose.beta i + Pose.beta j)))) := by
  have g := first_cost (s := ⟨i, .T⟩) (t := ⟨j, .T⟩) h (stock_fit j) (stock_fit j)
  rw [charge_eq, stock_packet] at g
  simp only [first, impulse, Sail.time_zero, Sail.spin_zero] at g
  exact g

lemma twin (q : Rib still) : q.gen.twin = q.gen := by cases q <;> rfl

theorem cross (h : i.1 ≠ j.1) (p q : Rib still) :
    Price pitch (chord still (p.oar i) (q.oar j) -
      ↑(wet i * wet j * swingAt i j p q)) := by
  rw [p.paired q (ne_of_apply_ne _ h), twin p, twin q]
  exact swing_cost (s := ⟨i, p⟩) (t := ⟨j, q⟩) h

lemma absent {s : Sail} (h : s.i.1 ≠ j.1) (hu : Fit u) (hv : Fit v)
    (e : kip2 v u = 0) :
    Price pitch (s.pass (packet j 0 true u) (packet j 0 true v)) := by
  have g := first_cost (t := ⟨j, .T⟩) h hu hv
  rw [e, mul_zero, sub_zero] at g
  exact g

lemma absent_pair {s : Sail} (h : s.i.1 ≠ j.1) (hu : Fit u) (hv : Fit v)
    (l : kip2 (Pale.seed j) u = 0) (r : kip2 v (Pale.seed j) = 0) :
    Price pitch
      (twine 0 (X j) (packet j 0 true u) (packet j 0 true v) (X s.i) s.Y s.Y) := by
  have g := (absent h hu (stock_fit j) (by rw [stock, kipK_left, l, mul_zero])).add
    (absent h (stock_fit j) hv (by rw [stock, kipK_right, r, mul_zero]))
  rw [stock_packet,
    pass_swap s (packet_tube _ .zero hu.band true).ess.1 (Xsoft j),
    pass_swap s (Xsoft j) (packet_tube _ .zero hv.band true).ess.1] at g
  exact g

theorem cross_float (q : Rib still) (h : i.1 ≠ j.1)
    {w} (hw : still.Float j w) :
    Price 0 (chord still (q.oar i) w) := by
  obtain ⟨_, _, a, f, g⟩ := hw.profiles
  have k : Price pitch (chord still (q.oar i) (plume • w)) := by
    rw [q.cross (hw.solo.ksmul plume) (ne_of_apply_ne _ h),
      still.fore_ksmul, still.rear_ksmul, a.fore, a.rear, twin q, k, b, neg_zero]
    obtain ⟨l, r⟩ := a.free hw.free
    exact absent_pair (s := ⟨i, q⟩) h f g l r
  rw [Tap.kR] at k
  have c := (plume_cost.ofK.inv.price).mul k
  rwa [inv_mul_cancel_left₀ plume_cost.ofK.ne_zero, neg_add_cancel] at c

/-! ## Shadows, with both signs of the radii -/

section
omit [WeaveTheory] [CLogTheory]

lemma wet_shadow (i) : Shadows (wet i) (weight i) := by
  rw [wet, mul_comm]
  exact (mass_shadow i).keelPrice (gain_square i) pitch_pos

namespace Toll
variable {T R : K} {a b : ℝ} (ha : Shadows T a) (hb : Shadows R b)
  (hne : a^2+b^2 ≠ 0)
include ha hb hne

lemma shadow : Shadows (Toll T R) (Pair.F a b + Sway.offset) := by
  have h2 : Shadows (2 : K) 2 := .ofNat 2
  have g := ha.pow 2
  have d := g.add (hb.pow 2)
  exact (((d.log hne).neg.div h2 two_ne_zero).add (g.div d hne)).add
    ((h2.log two_ne_zero).sub .one)

lemma pull_shadow : Shadows (pull T R) (Pair.f a b) :=
  (ha.mul ((ha.pow 2).sub (hb.pow 2))).div (((ha.pow 2).add (hb.pow 2)).pow _)
    (pow_ne_zero _ hne)

lemma pullR_shadow : Shadows (pullR T R) (Sway.fR a b) :=
  ((((Shadows.ofNat 2).neg.mul hb).mul ha).mul
    (((Shadows.ofNat 3).mul (ha.pow 2)).sub (hb.pow 2))).div
    (((ha.pow 2).add (hb.pow 2)).pow _) (pow_ne_zero _ hne)

lemma turn_shadow : Shadows (turn T R) (Pair.dR a b) :=
  (hb.neg.mul (((Shadows.ofNat 3).mul (ha.pow 2)).add (hb.pow 2))).div
    (((ha.pow 2).add (hb.pow 2)).pow _) (pow_ne_zero _ hne)

lemma pullT_shadow : Shadows (pullT T R) (Pair.fT a b) :=
  (((((Shadows.ofNat 6).mul (ha.pow 2)).mul (hb.pow 2)).sub (ha.pow 4)).sub (hb.pow 4)).div
    (((ha.pow 2).add (hb.pow 2)).pow _) (pow_ne_zero _ hne)

lemma turnR_shadow : Shadows (turnR T R) (Sway.dRR a b) :=
  ((((Shadows.ofNat 3).neg.mul (ha.pow 4)).add
    (((Shadows.ofNat 6).mul (ha.pow 2)).mul (hb.pow 2))).add (hb.pow 4)).div
    (((ha.pow 2).add (hb.pow 2)).pow _) (pow_ne_zero _ hne)

end Toll

abbrev dt := Sway.dt book.toPattern

def realSwing (i j : Side) (p q : Rib still) :=
  let t := dt i.1 j.1
  let a := arm i
  let b := arm j
  let r := a+b
  match p, q with
  | .T, .T => Pair.fT t r
  | .T, .D => Pair.f t r - b * Sway.fR t r
  | .D, .T => a * Sway.fR t r - Pair.f t r
  | .D, .D => Pair.F t r + Sway.offset - r * Pair.dR t r + a*b * Sway.dRR t r

lemma dt_shadow (i j) : Shadows (pose.T i - pose.T j) (dt i j) :=
  (time_shadow i).sub (time_shadow j)

lemma dt_ne {i j} (h : i ≠ j) : dt i j ≠ 0 :=
  sub_ne_zero.mpr (book_good.T_inj.ne h)

lemma dt_safe {i j} (h : i ≠ j) (r) : dt i j ^ 2 + r^2 ≠ 0 :=
  (add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero (dt_ne h)) (sq_nonneg _)).ne'

lemma realSwing_shadow (h : i.1 ≠ j.1) (p q : Rib still) :
    Shadows (swingAt i j p q) (realSwing i j p q) := by
  have a := dt_shadow i.1 j.1
  have u := beta_shadow i
  have v := beta_shadow j
  have b := u.add v
  have e := dt_safe h (arm i + arm j)
  cases p <;> cases q
  · exact pullT_shadow a b e
  · exact (pull_shadow a b e).sub (v.mul (pullR_shadow a b e))
  · exact (u.mul (pullR_shadow a b e)).sub (pull_shadow a b e)
  · exact ((Toll.shadow a b e).sub (b.mul (turn_shadow a b e))).add
      ((u.mul v).mul (turnR_shadow a b e))

end

lemma cross_shadow (h : i.1 ≠ j.1) (p q : Rib still) :
    Shadows (chord still (p.oar i) (q.oar j))
      ((weight i * weight j * realSwing i j p q : ℝ) : ℂ) :=
  (((wet_shadow i).mul (wet_shadow j)).mul (realSwing_shadow h p q)).ofK.keelPrice
    (cross h p q) pitch_pos

lemma mast_shadow (p q : Rib still) {i j : Chamber} (h : i ≠ j) :
    Shadows (chord still (p.mast i) (q.mast j))
      ((Dome.mass i * Dome.mass j * realSwing (major i) (major j) p q : ℝ) : ℂ) := by
  have e :=
    ((cross_shadow (i := major i) (j := major j) h p q).add
      (cross_shadow (i := major i) (j := minor j) h p q)).add
      ((cross_shadow (i := minor i) (j := major j) h p q).add
        (cross_shadow (i := minor i) (j := minor j) h p q))
  rw [p.tap_mast_left, q.tap_mast_right, q.tap_mast_right]
  simpa [weight, major, minor] using e

lemma force_shadow (h : i.1 ≠ j.1) :
    Shadows (push aft aft (direct 0 (X j)) (X i) (X i))
      ((weight i * weight j * (-Pair.f (dt i.1 j.1) (arm i + arm j)) : ℝ) : ℂ) :=
  (((wet_shadow i).mul (wet_shadow j)).mul (pull_shadow (dt_shadow _ _)
    ((beta_shadow i).add (beta_shadow j)) (dt_safe h _)).neg).ofK.keelPrice (force h) pitch_pos

end Jib

open WGeo.Prime (pose stem)

/-! ## Reconstructing a moving global row -/

namespace Rib
variable {m : Deck} (p q : Rib m)

def timed := ∑ i : Side, pose.T i.1 • p.oar i

def heave := p.yard + q.timed

lemma timed_sum : p.timed = ∑ i, pose.T i • p.mast i := by
  rw [timed, ruling_sum]
  simp only [mast, major, minor, smul_add]

lemma heave_fore (i) :
    m.fore (p.heave q) i = motion i p.gen + pose.T i.1 • motion i q.gen := by
  rw [heave, fore_add, timed, fore_sum, Fintype.sum_eq_single i,
    fore_ksmul, q.fore, p.fore_yard]
  exact fun j h => ((q.solo j).ksmul _ i h.symm).1

lemma heave_rear (i) :
    m.rear (p.heave q) i = motion i p.gen.twin + pose.T i.1 • motion i q.gen.twin := by
  rw [heave, rear_add, timed, rear_sum, Fintype.sum_eq_single i,
    rear_ksmul, q.rear, p.rear_yard]
  exact fun j h => ((q.solo j).ksmul _ i h.symm).2

lemma moor (g : m.Cue q.yard) (i v) :
    chord m (p.mast i) v = chord m (p.heave q) v -
      ∑ j ∈ Finset.univ.erase i,
        (chord m (p.mast j) v + ↑(pose.T j - pose.T i) * chord m (q.mast j) v) := by
  rw [backhaul, heave, Tap.addL, timed_sum, Tap.sumL,
    ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  simp only [Tap.kL, KC.ofK_sub, sub_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum]
  rw [q.backhaul, g.silent]
  ring

end Rib

/-! ## Dilation Ward identity -/

namespace Still

open Rib

abbrev global := D.heave T

lemma fore : still.fore global = dilate ∘ berth.X := by
  funext i
  rw [global, heave_fore]
  exact sub_add_cancel ..

lemma rear : still.rear global = dilate ∘ berth.X := by
  funext i
  rw [global, heave_rear]
  exact sub_add_cancel ..

variable {i : Side} {v : pins.V}

/-- Test variation has vanishing action derivative. -/
def quiet (i : Side) (v) :=
  kip2 (X i) (still.fore v i) + kip2 (still.rear v i) (X i) = 0

lemma quiet_motion (q : Rib still) (i) : quiet i (q.oar i) := by
  rw [quiet, q.fore, q.rear, motion, Gen.skew (Xsoft i) (Xsoft i), motion, neg_add_cancel]

def readout (i : Side) (f : KS2 → KC) (v) :=
  vary (field f) (X i) (still.fore v i) (still.rear v i)

lemma account (h : still.Solo v i) (b : quiet i v) :
    chord still global v =
      readout i (berth.V 0) v - ↑stem.σ * readout i 1 v := by
  rw [h.pulse, fore, rear, berth.dilate_pulse, kip2_conj_symm,
    kip2_sub_left, kip2_sub_left, kip2_sub_right, kip2_sub_right, kipK_left, kipK_left,
    kipK_right, kipK_right]
  rw [readout, vary, readout, vary, field_adj, berth.real, field_adj 1, star_one]
  rw [show berth.X i = X i from rfl, show berth.σ = stem.σ from rfl,
    eq_neg_of_add_eq_zero_left b]
  unfold field
  ring

lemma dilation {f} (hf : RegularZ pitch f Set.univ) (i) :
    readout i f (D.oar i) = -field f (X i) (X i) := by
  rw [readout, D.fore, D.rear, ← push_dilate f (Xsoft i) (Xsoft i) (softField hf i)]
  have a := push_aft f (X i) (X i)
  change field f (X i) (dilate (X i) - pose.T i.1 • aft (X i)) +
      field f (dilate (X i) - pose.T i.1 • aft (X i)) (X i) = _
  rw [field_adj]
  rw [push, field_adj f (X i)]
  rw [push, field_adj] at a
  unfold field at *
  rw [kip2_sub_right, kip2_sub_left, kipK_right, kipK_left, eq_neg_of_add_eq_zero_left a]
  ring

lemma bell_td (i) :
    bell (T.oar i) (D.oar i) = KC.I * Pale.mass i := by
  rw [t_row, ← readout, dilation (f := 1) (RegularZ.const _), field_energy, neg_mul_neg]

lemma bell_mast (i j) : bell (T.mast i) (D.mast j) =
    if i = j then KC.I * ↑(K.real (Dome.mass j)) else 0 := by
  rw [mast_pair, bell_td, bell_td, ← mul_add, ← KC.ofK_add, total_mass]

lemma record (i) :
    chord still global (D.oar i) = ↑stem.σ * Pale.mass i - field (berth.V 0) (X i) (X i) := by
  rw [account (D.solo i) (quiet_motion D i), dilation smooth, dilation (f := 1) (RegularZ.const _),
    field_energy]
  ring

def tax := book.level + book.total * Sway.offset

lemma tax_shadow : Shadows sill (-book.factor * tax) := sill_shadow

lemma pot_probe (i) : Transfer.Samples i (field (berth.V 0)) sill :=
  Transfer.pot_samples i

lemma ext_shadow (i) : Shadows (field (berth.V 0) (X i) (X i))
    ((-book.factor * tax * weight i : ℝ) : ℂ) := by
  have r := ((pot_probe i).small (stock_fit i) (stock_fit i)).center
  have g : g i 0 / Pose.beta i = Pose.f i := by
    rw [g_zero, mul_div_cancel_left₀ _ (beta_cost i).ne_zero]
  rw [Transfer.residual, Transfer.sample, stock_packet, stock_kip, g, KC.smul_def,
    ← KC.ofK_mul, mul_assoc] at r
  exact (tax_shadow.mul (Jib.wet_shadow i)).ofK.keelPrice r (by norm_num)

lemma register (i) : Shadows (chord still global (D.oar i))
    ((book.factor * (book.total + tax) * weight i : ℝ) : ℂ) := by
  rw [record, total]
  have e := (((Shadows.real (book.factor * book.total)).ofK).mul
    (mass_shadow i).ofK).sub (ext_shadow i)
  rw [← Complex.ofReal_mul, ← Complex.ofReal_sub] at e
  convert e using 2
  ring

lemma register_mast (i) : Shadows (chord still global (D.mast i))
    ((book.factor ^ 2 * book.m i * (book.total + tax) : ℝ) : ℂ) := by
  rw [D.tap_mast_right]
  have e := (register (major i)).add (register (minor i))
  rw [← Complex.ofReal_add,
    show weight (major i) = book.factor * book.m i from rfl,
    show weight (minor i) = 0 from rfl] at e
  convert e using 2
  ring

lemma sample_cross {F : Probe} {c : K} (s : Transfer.Samples i F c)
    {u v : Screen} (hu : Sideband.Fit u) (hv : Sideband.Fit v)
    (h : kip2 u v = 0) : Price 0.9 (F (packet i 0 true u) (packet i 0 true v)) := by
  have e := (s.small hu hv).center
  rwa [Transfer.residual, Transfer.sample, h, smul_zero, sub_zero] at e

lemma mixed_global (hv : still.Float i v) : Price (-0.2) (chord still global v) := by
  obtain ⟨x, y, a, b, c⟩ := hv.profiles
  have l : still.fore (plume • v) i = packet i 0 true x := by
    rw [still.fore_ksmul, a.fore]; rfl
  have r : still.rear (plume • v) i = packet i 0 true y := by
    rw [still.rear_ksmul, a.rear, k, neg_zero]; rfl
  obtain ⟨px, py⟩ := a.free hv.free
  have hx : kip2 (stock i) x = 0 := by rw [stock, kipK_left, px, mul_zero]
  have hy : kip2 y (stock i) = 0 := by rw [stock, kipK_right, py, mul_zero]
  have q : quiet i (plume • v) := by
    rw [quiet, l, r, ← stock_packet,
      packet_kip _ .zero (stock_band _) b.band, packet_kip _ .zero c.band (stock_band _),
      hx, hy, mul_zero, zero_add]
  have receipt {f d} (s : Transfer.Samples i (field f) d) :
      Price 0.9 (readout i f (plume • v)) := by
    rw [readout, l, r, ← stock_packet]
    exact (sample_cross s (stock_fit i) b hx).add (sample_cross s c (stock_fit i) hy)
  have p : Price 0.9 (chord still global (plume • v)) := by
    rw [account (hv.solo.ksmul _) q]
    fprice [receipt (pot_probe i), receipt (Transfer.energy_samples i)]
  rw [Tap.kR] at p
  have e := plume_cost.ofK.inv.price.mul p
  rw [inv_mul_cancel_left₀ plume_cost.ofK.ne_zero] at e
  exact e.mono (by linarith only [range.2])

variable [WeaveTheory] [CLogTheory]

lemma mixed_float (q : Rib still) (hv : still.Float i v) (j) :
    Price (-0.2) (chord still (q.mast j) v) := by
  have off (q : Rib still) (j) (h : j ≠ i.1) :
      Price 0 (chord still (q.mast j) v) := by
    rw [q.tap_mast_left]
    exact (Jib.cross_float q h hv).add (Jib.cross_float q h hv)
  cases q with
  | T =>
    refine (T.back_cost _ ?_ (off T) j).mono (by norm_num)
    rw [cueT.silent]; exact Price.zero
  | D =>
    by_cases h : j = i.1
    · rw [D.moor T cueT]
      refine (mixed_global hv).sub (Price.sum fun k hk => ?_)
      have e : k ≠ i.1 := h ▸ (Finset.mem_erase.mp hk).1
      fprice [off D k e, off T k e]
    exact (off D _ h).mono (by norm_num)

/-! ## Raw dilation diagonal

The expression given by the global Ward identity for a dilation
test in chamber i is

`factor² * m_i * (tax + total)`.

Off diagonal, Euler simplifies the combination (Hessian against
a centered dilation plus multiple of time translation) to

`delay + 1 - R_i dR - R_i² dRR`

with the mass factors omitted. So the diagonal Hessian follows
by subtraction.
-/

local notation "pattern" => book.toPattern

section
omit [WeaveTheory] [CLogTheory]

lemma tax_bill (i) :
    tax = book.lock i - book.R i * book.dilation i +
      ∑ j, book.m j * Sway.delay pattern i j := by
  unfold tax WGeo.Pattern.lock Sway.delay Sway.dt Sway.rad WGeo.Pattern.total
  simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul]
  ring

def piece (i j) :=
  book.m j * (Sway.delay pattern i j + 1 -
    book.R i * Pair.dR (Jib.dt i j) (Sway.rad pattern i j))

lemma sum_piece (i) : book.total + tax = book.lock i + ∑ j, piece i j := by
  rw [tax_bill i]
  have e (j) : piece i j =
      book.m j * Sway.delay pattern i j + book.m j -
      book.R i * (book.m j * Pair.dR (Jib.dt i j) (Sway.rad pattern i j)) := by
    unfold piece; ring
  simp only [e, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    WGeo.Pattern.total, WGeo.Pattern.dilation, Jib.dt, Sway.dt, Sway.rad]
  ring

lemma own (i) : piece i i =
    book.m i * (Sway.delay pattern i i + 3/2) := by
  have e : book.R i * Pair.dR (Jib.dt i i) (Sway.rad pattern i i) = -1/2 := by
    rw [Jib.dt, Sway.dt, Sway.rad, sub_self, ← two_mul, Pair.dR]
    have := book_good.R_pos i
    field_simp
    ring
  rw [piece, e]; ring

lemma euler {t r : ℝ} (ne : t^2+r^2 ≠ 0) :
    t * Pair.f t r - r * Pair.dR t r = 1 := by
  unfold Pair.f Pair.dR; field_simp; ring

lemma euler' {t r : ℝ} (ne : t^2+r^2 ≠ 0) :
    r * Sway.dRR t r - t * Sway.fR t r = -Pair.dR t r := by
  unfold Pair.dR Sway.fR Sway.dRR; field_simp; ring

lemma bend_mass (i j) :
    book.m i * Sway.xxBend pattern i j =
      book.m j * book.R i^2 * Sway.dRR (Jib.dt i j) (Sway.rad pattern i j) := by
  unfold Sway.xxBend Jib.dt
  have := book_good.m_pos i; field_simp

def gap (i j) := piece i j - book.m i * Sway.xxBend pattern i j

lemma gap_eq {i j} (h : i ≠ j) :
    gap i j = book.m j *
      (Jib.realSwing (major i) (major j) D D -
       Jib.dt i j * Jib.realSwing (major i) (major j) D T) := by
  rw [gap, piece, bend_mass]
  dsimp only [Jib.realSwing, major]
  rw [show arm (i, false) = book.R i from rfl,
    show arm (j, false) = book.R j from rfl]
  unfold Sway.delay Sway.rad
  have ne := Jib.dt_safe h (book.R i + book.R j)
  linear_combination -book.m j * euler ne - book.m j * book.R i * euler' ne

lemma gap_sum (i) :
    book.total + tax - ∑ j ∈ Finset.univ.erase i, gap i j =
    book.m i * Sway.xx pattern i i := by
  rw [sum_piece i, Sway.xx, ite_eq_left rfl,
    ← Finset.add_sum_erase _ _ (Finset.mem_univ i), own]
  simp only [gap, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have := book_good.m_pos i
  field_simp
  ring

end

lemma fee {i j} (h : i ≠ j) :
    Shadows
      (chord still (D.mast j) (D.mast i) +
       ↑(pose.T j - pose.T i) * chord still (T.mast j) (D.mast i))
      ((book.factor^2 * book.m i * gap i j : ℝ) : ℂ) := by
  have e := ((Jib.mast_shadow D D h).add
    ((Jib.dt_shadow i j).neg.ofK.mul (Jib.mast_shadow D T h))).conj
  rw [map_add, map_mul, neg_sub, KC.conj_ofK, Tap.flip, Tap.flip,
    ← Complex.ofReal_mul, ← Complex.ofReal_add, Complex.conj_ofReal] at e
  rw [gap_eq h]
  convert e using 2; unfold Dome.mass; ring

lemma dd (i j) :
    Shadows (chord still (D.mast i) (D.mast j))
      ((book.factor^2 * book.m i * (book.m j * Sway.xx pattern i j) : ℝ) : ℂ) := by
  by_cases h : i = j
  · subst j
    rw [D.moor T cueT, ← gap_sum, mul_sub, Finset.mul_sum,
      Complex.ofReal_sub, Complex.ofReal_sum]
    exact (register_mast i).sub (Shadows.sum fun j e => fee (Finset.mem_erase.mp e).1.symm)
  · have e := Jib.mast_shadow D D h
    rw [show Jib.realSwing (major i) (major j) D D = Sway.xx pattern i j by
      rw [Sway.xx, ite_eq_right h]; rfl] at e
    convert e using 2; unfold Dome.mass; ring

end Still

/-- Closing a translational row against a test from a given
chamber, with off-diagonal estimates. -/
lemma close_shadow {d : Deck} (q : Rib d) (h : d.Cue q.yard)
    (v : pins.V) (j : Chamber) (e : Chamber → Chamber → ℂ) (scale : ℂ)
    (off : ∀ i ≠ j, Shadows (chord d (q.mast i) v) (scale * e i j))
    (i) :
    Shadows (chord d (q.mast i) v) (scale * Sway.close e i j) := by
  rw [Sway.close]
  split
  · subst j
    rw [q.backhaul, h.silent, zero_sub, mul_neg, Finset.mul_sum]
    exact (Shadows.sum fun k hk => off k (Finset.mem_erase.mp hk).1).neg
  · exact off i ‹_›

lemma close_real {d : Deck} (q : Rib d) (h : d.Cue q.yard)
    (v : pins.V) (j : Chamber) (e : Chamber → Chamber → ℝ) (scale : ℂ)
    (off : ∀ i ≠ j, Shadows (chord d (q.mast i) v) (scale * e i j))
    (i) :
    Shadows (chord d (q.mast i) v) (scale * Sway.close e i j) := by
  have g := close_shadow q h v j (fun i j => e i j) scale off i
  simpa [Sway.close, apply_ite Complex.ofReal] using g

section
variable {M : Type} (C : M → pins.V) (i j : M)

lemma energy_entry (d : Deck) (h : d.b = true) :
    Vane.energy d.k C i j = chord d (C i) (C j) := by
  rw [chord_def, play, h]
  rfl

lemma signature_entry :
    Vane.signature C i j = bell (C i) (C j) := by
  rw [bell_def]
  rfl
end

open Sum (inl inr)
open Dome (Strut)

lemma cut_shadow {cut : Tap} {C : Strut → pins.V} {p : Sway.Bow book.n}
    (z : ∀ i j, Shadows (cut.tone (C (inl i)) (C (inl j))) ((book.factor : ℂ)^2 * p.zz i j))
    (m : ∀ i j, Shadows (cut.tone (C (inl i)) (C (inr j))) ((book.factor : ℂ)^2 * p.zp i j))
    (a : ∀ i j, Shadows (cut.tone (C (inr i)) (C (inr j))) ((book.factor : ℂ)^2 * p.pp i j))
    (i j) :
    Shadows (cut.tone (C i) (C j)) (Vane.cut p i j) := by
  rcases i with i|i <;> rcases j with j|j
  · exact z i j
  · exact m i j
  · have e := (m j i).conj
    rw [Tap.flip, map_mul, map_pow, Complex.conj_ofReal] at e
    exact e
  · exact a i j

namespace Still
open Rib

def ratio (i) := -(load i)⁻¹

@[scoped fprice] lemma ratio_cost (i) : Price 0 (ratio i) := by
  unfold ratio; fprice

lemma ratio_shadow (i) : Shadows (ratio i) (-(book.m i)⁻¹) :=
  ((load_shadow i).inv (book_good.m_pos i).ne').neg

def mast : Strut → pins.V :=
  Sum.elim T.mast fun i => ratio i • D.mast i

lemma slim (i) : Thin (mast i) := by
  rcases i with i|i
  · exact T.mast_thin i
  · exact Supported.ksmul (D.mast_thin i) _

@[scoped fprice] lemma mass_cost (i) : Price (-1) (mast i) := by
  cases i <;> simp only [mast, Sum.elim_inl, Sum.elim_inr] <;> fprice with [range.2]

lemma sig_cross (i j) :
    Shadows (bell (mast (inl i)) (mast (inr j)))
      (-(book.factor * if i = j then Complex.I else 0)) := by
  rw [mast, Sum.elim_inl, Sum.elim_inr, Tap.kR, bell_mast]
  split
  · subst j
    have g := (ratio_shadow i).ofK.mul (Shadows.I.mul (Shadows.real (Dome.mass i)).ofK)
    convert g using 1
    unfold Dome.mass
    push_cast
    have e := Complex.ofReal_ne_zero.mpr (book_good.m_pos i).ne'
    field_simp
  · rw [mul_zero, mul_zero, neg_zero]; exact .zero

lemma sig_zero (q : Rib still) (i j) : bell (q.mast i) (q.mast j) = 0 := by
  simp [mast_pair, q.self_zero rfl]

lemma sig (i j) : Shadows (bell (mast i) (mast j)) (Vane.levelSig i j) := by
  rcases i with i|i <;> rcases j with j|j <;>
    simp [Vane.levelSig, Vane.cardan, Sway.levelBow, Matrix.diagonal_apply]
  · rw [mast, Sum.elim_inl, Sum.elim_inl, sig_zero]
    exact .zero
  · simpa using sig_cross i j
  · rw [← Tap.flip]
    simpa [eq_comm, apply_ite (starRingEnd ℂ)] using (sig_cross j i).conj
  · rw [mast, Sum.elim_inr, Sum.elim_inr, Tap.kL, Tap.kR, sig_zero, mul_zero, mul_zero]
    exact .zero

variable [WeaveTheory] [CLogTheory]

local notation "P" => book.toPattern

lemma energy (i j) : Shadows (chord still (mast i) (mast j)) (Vane.levelEnergy i j) := by
  apply cut_shadow
  · intro i j
    refine close_real T cueT _ j (Sway.tt P) _ ?_ i
    intro k h
    rw [mast, Sum.elim_inl]
    have g := Jib.mast_shadow T T h
    rw [← Complex.ofReal_pow, ← Complex.ofReal_mul]
    convert g using 2
    rw [Sway.tt,
      show Jib.realSwing (major k) (major j) T T =
        Pair.fT (Sway.dt P k j) (Sway.rad P k j) from rfl]
    unfold Dome.mass
    ring
  · intro i j
    refine close_real T cueT _ j (Sway.tx P) _ ?_ i
    intro k h
    rw [mast, Sum.elim_inr, Tap.kR, ← Complex.ofReal_pow, ← Complex.ofReal_mul]
    have g := (ratio_shadow j).ofK.mul (Jib.mast_shadow T D h)
    rw [← Complex.ofReal_mul] at g
    convert g using 2
    rw [Sway.tx, show Jib.realSwing (major k) (major j) T D =
      book.pull k j - book.R j * Sway.fR (Sway.dt P k j) (Sway.rad P k j) from rfl]
    unfold Dome.mass
    have := book_good.m_pos j
    field_simp
    ring
  · intro i j
    dsimp only [Sway.levelBow]
    rw [mast, Sum.elim_inr, Sum.elim_inr, Tap.kL, Tap.kR,
      ← Complex.ofReal_pow, ← Complex.ofReal_mul]
    have g := (ratio_shadow i).ofK.mul ((ratio_shadow j).ofK.mul (dd i j))
    simp only [← Complex.ofReal_mul] at g
    convert g using 2
    have pi := book_good.m_pos i
    have pj := book_good.m_pos j
    field_simp

/-! ## Full still chart -/

open Shuttle

abbrev Index := Strut ⊕ Zip

lemma count : Fintype.card Index = 6*book.n := by
  rw [Fintype.card_sum, Shuttle.card]
  simp [Dome.Strut]; omega

def col : Index → pins.V := Sum.elim mast phase

lemma thin_col (i) : Thin (col i) := by
  rcases i with i|i
  · exact slim i
  · exact Shuttle.thin _ _ _

lemma price_col (i) : Price (-10) (col i) := by
  rcases i with i|i
  · exact (mass_cost i).mono (by norm_num)
  · exact price still 6 (by norm_num) _

lemma sig_cost {v} (h : still.Free v) (pv : Price 0 v) (i) :
    Price 0 (bell (col i) v) := by
  rcases i with (i|i)|i
  · exact T.mast_bell_cost h pv i
  · rw [col, Sum.elim_inl, mast, Sum.elim_inr, Tap.kL]
    fprice [D.mast_bell_cost h pv i]
  · rw [col, Sum.elim_inr, phase, off _ _ h]; exact Price.zero

lemma row_cost {v} (h : still.Free v) (hv : Thin v) (pv : Price 0 v) (i) :
    Price (-0.2) (chord still (col i) v) := by
  have g (q : Rib still) (i) : Price (-0.2) (chord still (q.mast i) v) :=
    floating_cost h hv pv _ fun _ _ a => mixed_float q a i
  rcases i with (i|i)|i
  · exact g T i
  · rw [col, Sum.elim_inl, mast, Sum.elim_inr, Tap.kL]
    fprice [g D i]
  · exact (phase_quiet i (pv.mono (by norm_num))).mono (by norm_num)

lemma sig_cross_phase (i j) : Shadows (bell (phase i) (mast j)) 0 := by
  rcases j with j|j
  · exact ((phase_cross T i j).high (by norm_num)).shadows
  · rw [mast, Sum.elim_inr, Tap.kR]
    apply High.shadows
    fprice [phase_cross D i j]

lemma energy_cross_phase (i j) : Shadows (chord still (phase i) (mast j)) 0 :=
  ((phase_quiet i (mass_cost j)).high (by norm_num)).shadows

lemma sig_mat :
    Shadows (Vane.signature col) (Matrix.fromBlocks Vane.levelSig 0 0 snap) := by
  refine shadows_matrix_iff.mpr fun i j => ?_
  rw [signature_entry]
  rcases i with i|i <;> rcases j with j|j
  · exact sig i j
  · rw [← Tap.flip, Matrix.fromBlocks_apply₁₂, Matrix.zero_apply, ← map_zero (starRingEnd ℂ)]
    exact (sig_cross_phase j i).conj
  · exact sig_cross_phase i j
  · exact sig_shadow _ _ _ _

lemma energy_mat :
    Shadows (Vane.energy still.k col) (Matrix.fromBlocks Vane.levelEnergy 0 0 0) := by
  refine shadows_matrix_iff.mpr fun i j => ?_
  rw [energy_entry _ _ _ _ rfl]
  rcases i with i|i <;> rcases j with j|j
  · exact energy i j
  · rw [← Tap.flip, Matrix.fromBlocks_apply₁₂, Matrix.zero_apply, ← map_zero (starRingEnd ℂ)]
    exact (energy_cross_phase j i).conj
  · exact energy_cross_phase i j
  · exact ((phase_pair i j).high (by norm_num)).shadows

lemma control {L} (p : Price 0 L) {U} (gate : still.Gate U) :
    Vane.Control L still.k col U 1.1 where
  good := still.good p
  herm := still.herm
  ballast := by
    let u : Index → KC := Sum.elim (Sum.elim (fun _ => 1) (fun _ => 0)) (fun _ => 0)
    have pu : Price 0 u := by
      rintro ((i|i)|i)
      · exact Price.one
      · exact Price.zero
      · exact Price.zero
    refine still.ballast p pu ?_
    have e : pins.frame col u = T.yard := by
      simp [Pins.frame_def, u, col, Fintype.sum_sum_type, mast, yard]
    rw [e]
    exact cueT
  narrow := thin_col
  scale := price_col
  gate := gate.thin
  test v hv hn hp := by
    have f := gate.free v hv
    refine ⟨gate.negative v hv hn, fun i => ?_, fun i => ?_⟩
    · rw [← bell_def]
      exact sig_cost f hp i
    · change Price _ ((col i).ip (still.play v))
      rw [chord_raw]
      fprice [row_cost f hn hp i] with [slack]

theorem stable [TrackTheory] [Horizontal] [Sway.MotionClear] [BookHorizontal]
    {L} (p : Price 0 L) : (band L cursor 0 true).Stable (c 19) := by
  obtain ⟨_, gate⟩ := still.gates (ι := Index) (by rw [count, Deck.count, Deck.k, ite_eq_left rfl])
  refine (control p gate).gentle ?_ energy_mat sig_mat ?_
  · exact Vane.level_margin.join (.zero Vane.limit_pos
      (fun _ => Matrix.eq_zero_of_mulVec_eq_zero snap_det))
  · rw [count]; omega

end Still

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.WStable.Skiff
