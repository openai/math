module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Bridge.Bow
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.KinCov
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.PictureTheory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.CollarGaussTheory
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcRender
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseFair
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseZPrice

/-!
# Screen face in body coordinates

On and quite close to the screen, our body charts are particularly
simple: just a clock and a rotation. Here we apply screw covariance
to transport both screen laws. Our choice of clock and rotation
normalizes the lapse and brings the spin to zero (modulo the
optional closure offset). This also gives the whitening hypothesis
for the Gaussian measurements.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Bridge

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

-- Internal sequence of lemmas sharing theory assumptions.

set_option linter.unusedSectionVars false

@[expose] public section
noncomputable section
open scoped RealArith
open ZoomCalc AxK Ext Wave Echo
open scoped Matrix
open Kiosk

section
variable [Zoom] [AxK.Theory]

open Kin (face conormal)

lemma cabin_rad {x} (hx : x ∈ Kin.cabin) : ExactPrice 0 (srad x) :=
  ⟨(show Price 0 (4:K) by zprice []).of_abs_le (by
    rw [abs_of_nonneg (srad_nonneg _)]
    exact hx.2.trans (le_abs_self _)),
   (show Low 0 (3:K) by zprice []).of_abs_le (by
    rw [abs_of_nonneg (show (0:K) ≤ 3 by norm_num)]
    exact hx.1.trans (le_abs_self _))⟩

lemma arm (n : KS2) : krad n.1 = 1 := by rw [krad_def, n.2, K.sqrt_one]

lemma face_radius (T n) : srad (face T n) = 3 := by
  rw [srad_krad, face, ksp_ktx, krad_smul, arm]
  norm_num

lemma face_cabin (T n) : face T n ∈ Kin.cabin :=
  show srad _ ∈ Set.Icc 3 4 by rw [face_radius]; exact ⟨le_rfl, by norm_num⟩

lemma face_dir (T n) : sdir (face T n) = n.1 := by
  rw [sdir, face_radius, face, ksp_ktx, inv_smul_smul₀ (by norm_num : (3:K) ≠ 0)]

lemma conormal_face (T n) : conormal (face T n) = -ktx 0 n.1 := by
  rw [← face_dir T]; rfl

lemma spoke (n : KS2) : ktx 0 n.1 ⬝ᵥ ktx 0 n.1 = 1 := by
  rw [dotProduct, Fin.sum_univ_succ]
  simpa only [ktx, Fin.cons_zero, Fin.cons_succ, mul_zero, zero_add, dotProduct] using n.2

lemma schwarz_spoke (T n) : schwarz 1 (face T n) *ᵥ ktx 0 n.1 = (3:K) • ktx 0 n.1 := by
  have z : dt ⬝ᵥ ktx 0 n.1 = 0 := by
    simp [dotProduct, dt, vec4, ktx]
  have e : keta 4 *ᵥ ktx 0 n.1 = ktx 0 n.1 := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i <;> simp [keta, ktx, Matrix.mulVec_diagonal]
  simp only [schwarz, schwarzFar, face_radius, face_dir, KerrK.square, Matrix.add_mulVec,
    Matrix.smul_mulVec, Matrix.vecMulVec_mulVec, spoke, z, e]
  norm_num
  rw [show (3:K) = 1 + 2 by norm_num, add_smul, one_smul]

lemma timelike {q : ℝ} {g : Inn} {T n}
    (hq : 0 < q) (p : Price 0 (g (face T n)))
    (d : ExactPrice 0 (g (face T n)).det)
    (h : Price q (g (face T n) - schwarz 1 (face T n))) :
    0 < WAction.Skin.lsq g Kin.conormal (face T n) := by
  rw [WAction.Skin.lsq, WAction.Skin.w, conormal_face, Matrix.mulVec_neg, neg_dotProduct,
    dotProduct_neg, neg_neg]
  let X := ktx 0 n.1
  let G := g (face T n)
  have px : Price 0 X :=
    Price.zero.ktx (price_krad_iff.mp (by rw [arm]; exact .one))
  have pi : Price 0 G⁻¹ := by simpa using p.matrix_invZ d.low
  have w := px.dotZ (pi.mulVec (h.mulVec px))
  rw [Matrix.sub_mulVec, Matrix.mulVec_sub, Matrix.mulVec_mulVec,
    Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr d.ne_zero),
    schwarz_spoke, Matrix.one_mulVec, Matrix.mulVec_smul, dotProduct_sub, spoke,
    dotProduct_smul, smul_eq_mul] at w
  exact pos_of_mul_pos_right (positive (w.sub_symm.high (by rarith [hq]))) (by norm_num)

/-! ## Rotating the knob -/

lemma val_ne (n : KS2) : n.1 ≠ 0 := fun h => by
  have e := n.2
  rw [h, zero_dotProduct] at e
  exact zero_ne_one e

variable {A B : Type} [Reps A B] {S : Set A} {f : A → KS2} {z : A → K}

lemma lifts_val (h : LiftsOn f S) : LiftsOn (fun x => (f x).1) S := by
  obtain ⟨g,h⟩ := h
  exact ⟨fun x => (g x).1, fun _ hx _ t => (h hx t).ksph_val⟩

lemma val_lifts (h : LiftsOn (fun x => (f x).1) S) : LiftsOn f S := by
  obtain ⟨g,h⟩ := h
  exact ⟨fun x => sph.toSph (g x), fun x hx _ t => by
    simpa only [KSph.toSph_val_self] using (h hx t).toSph (val_ne _)⟩

lemma point_turn (t n) : (turn t n).1 = turntable t *ᵥ n.1 := by
  change ksp (rot _ _) = _
  rw [ksp_rot, ksp_ktx]

lemma lifts_turn (h : LiftsOn z S) (g : LiftsOn f S) :
    LiftsOn (fun x => turn (z x) (f x)) S := by
  apply val_lifts
  simp only [point_turn]
  exact (turn_lifts.comp h (fun _ _ => Set.mem_univ _)).mulVec (lifts_val g)

lemma turn_sum (s t n) : turn (s+t) n = turn s (turn t n) := by
  apply Subtype.ext
  simp only [point_turn, turn_add, Matrix.mulVec_mulVec]

lemma turn_ball (t) {n n' : KS2} {p} (h : n' ∈ kBall p n) :
    turn t n' ∈ kBall p (turn t n) := by
  change High _ ((turn t n').1 - (turn t n).1)
  rw [point_turn, point_turn, ← Matrix.mulVec_sub]
  exact hvecr (turn_price _) h

lemma turn_arc (t) {n : K → KS2} (h : Arc n) : Arc (fun z => turn t (n z)) := by
  rw [KSph.arc_iff]
  simp only [point_turn]
  exact arc_vec (.const _) h.ksph_val

lemma turn_minus (t n) : turn t (-n) = -turn t n := by
  apply Subtype.ext
  change (turn t (-n)).1 = -(turn t n).1
  rw [point_turn, point_turn, ← Matrix.mulVec_neg]; rfl

end

namespace Shuttle
open Kin (face)

variable [Request] [Design] [Block] [Loom] [Tidy]
variable [ArcTheory] [ElemTheory] [AxK.Theory] [AFTheory]
variable [BellTheory] [TidyTheory] [Tip.TiltTheory]
variable [GenericTheory] [Cal.ZoomTheory]
variable [TransferTheory] [FilterTheory]
variable [SS.ToolsTheory]
variable [Kin.BridgeTheory]
variable [PictureTheory] [Kin.CovTheory]
variable (R : Shuttle) {x : KV 4}

lemma cabin_hoop (hx : x ∈ Kin.cabin) : R.Hoop 0 x :=
  ⟨le_rfl, by fare, by rw [neg_zero]; exact cabin_rad hx⟩

lemma cabin_yard (hx : x ∈ Kin.cabin) : x ∈ R.yard :=
  ⟨Or.inl hx.1, (R.cabin_hoop hx).high⟩

lemma tray_disc (hx : x ∈ Kin.cabin) : kBall R.w x = discAF R.w x := by
  rw [discAF_eq (R.cabin_hoop hx).rad, sub_zero]; rfl

lemma tray_yard : kThick R.w Kin.cabin ⊆ R.yard :=
  fun _ ⟨_,hx,hy⟩ => yard_disc (R.cabin_yard hx) hy

lemma cabin_close : CostF (lumen/4) (R.cabin - R.q.g) := by
  intro x hx
  exact (PictureTheory.pilot R.worthy R.picture (R.lapse_dif.mono (by fare))
    (R.omega.mono (by fare))).1 x ⟨hx.1,(cabin_rad hx).price.mono (by price [])⟩

lemma schwarz_close {g : Inn} (h : CostF (lumen/4) (g - R.q.g)) :
    ∃ q > 0, ∀ x ∈ Kin.cabin, Price q (g x - schwarz 1 x) := by
  obtain ⟨q,hq,c⟩ := R.worthy.close
  refine ⟨min q (lumen/4),lt_min hq (by fare),fun x hx => ?_⟩
  have a : Price q (R.q.g x - schwarz 1 x) := by
    simpa using c.val (R.cabin_yard hx).1 (R.cabin_hoop hx).rad
  exact ((show Price _ (g x - _) from h x hx).mono (min_le_right ..)).sub_trans
    (a.mono (min_le_left ..))

lemma cabin_booth (T) : Booth R.w R.cabin T := by
  obtain ⟨q,hq,c⟩ := R.schwarz_close R.cabin_close
  exact ⟨R.inside.wide.bulk.reg.mono fun _ h => h.1, fun _ h => R.inside.wide.sym _ h.1,
    q,hq,fun _ h => c _ h.1⟩

lemma cabin_cost (hx : x ∈ Kin.cabin) : Price 0 (R.cabin x) :=
  recover ((R.cabin_close x hx).mono (by fare)) (R.pilot_price (R.cabin_yard hx).1)

lemma cabin_skin (T) : Kin.SkinOK T R.cabin := by
  have d (x) (hx : x ∈ Kin.cabin) : ExactPrice 0 (R.cabin x).det :=
    exact_move (R.facts.det (R.cabin_yard hx).1).2
      ((det_gap (by fare) (R.pilot_price (R.cabin_yard hx).1)
        (show Price _ (R.cabin x - R.q.g x) from R.cabin_close x hx)).high (by fare))
  refine ⟨⟨⟨_,R.inside.wide.bulk.reg.mono (by rintro _ ⟨n,rfl⟩; exact face_cabin ..)⟩, ?_⟩,
    fun n => (d _ (face_cabin T n)).ne_zero,fun n => ?_⟩
  · intro n
    filter_upwards [disc_mem_nhdsZ (p := R.w) (x := face T n)] with x hx
    exact (R.roof_exists _ (yard_disc (R.cabin_yard (face_cabin ..)) hx)).choose_spec.symm
      R.full (R.inside.fit.symm 0)
  · obtain ⟨_,hq,c⟩ := R.schwarz_close R.cabin_close
    exact timelike hq (R.cabin_cost (face_cabin ..)) (d _ (face_cabin ..)) (c _ (face_cabin ..))

lemma reading_reg (i) : RegularZ R.w (R.reading i) Kin.cabin :=
  ⟨(R.reading_lifts i).mono R.tray_yard, fun _ hx => by
    rw [R.tray_disc hx]
    exact reading_analytic (R.cabin_yard hx) i⟩

lemma reading_booth (i T) : Booth R.w (R.reading i) T := by
  obtain ⟨q,hq,c⟩ := R.schwarz_close (g := R.reading i)
    (fun x hx => ((R.cabin_hoop hx).gap (by fare) (R.cabin_yard hx).1 i).mono (by fare))
  exact ⟨(R.reading_reg i).mono (fun _ h => h.1),
    fun _ h => (R.cabin_hoop h.1).symmetric (R.cabin_yard h.1).1 i,q,hq,fun _ h => c _ h.1⟩

abbrev pair : Kin.Pair := (R.cabin, R.knob)

lemma tick_eq (T) : dialL R.pair.2 T = R.tick (ftn*T) := by
  rw [tick,mul_div_cancel_left₀ _ (mon_pos _).ne']; rfl

lemma turn_eq (T) : dialV R.pair.2 T = ftn * R.turn (ftn*T) := by
  rw [turn,mul_div_cancel_left₀ _ (mon_pos _).ne', mul_div_cancel₀ _ (mon_pos _).ne']
  rfl

lemma turn_price_small (t) : High 0 (R.turn t) :=
  (recover ((R.turn_dif t).mono (by fare)) R.omega).high (by fare)

lemma nearPilot : NearPilot R.q R.pair := by
  constructor
  · refine ⟨fun _ => R.cabin_cost, fun p => ?_⟩
    have h := (R.picture.knows.bell p.2).price (ftn * p.1)
    rw [mul_div_cancel_left₀ _ (mon_pos _).ne'] at h
    exact h
  · exact fun x hx => (R.cabin_close x hx).mono (by fare)
  · intro T
    rw [R.tick_eq]; exact (((R.tick_dif _).mono (by fare)).sub_trans R.lapse_dif).mono (by fare)
  · intro T
    rw [R.tick_eq, R.tick_eq]
    exact ((R.tick_dif _).sub_trans (R.tick_dif _).sub_symm).mono (by fare)
  · intro T
    rw [R.turn_eq]
    exact pmull (Price.mon life) (R.turn_price_small _).price

/-! ## Shape adjustment -/

lemma shape_regular (T) : RegularZ R.w (R.knob T).1 Set.univ :=
  ⟨(R.picture.knows.lifts.fst.comp ((LiftsOn.const T).pair .id) (fun _ _ => Set.mem_univ _)),
    fun _ _ => R.picture.knows.hol ..⟩

lemma shape_angle (T n) (b) :
    Hol (fun z => (R.knob T).1 (AxK.turn z n)) (disc (2*R.k) b) := by
  have h := R.picture.knows.yaw T (AxK.turn b n)
  intro v av mv
  have q z : KSph.toSph (ksp (rot (z-b) (ktx 0 (AxK.turn b n).1))) = AxK.turn z n := by
    change KSph.toSph (AxK.turn (z-b) (AxK.turn b n)).1 = _
    rw [← turn_sum, sub_add_cancel, KSph.toSph_val_self]
  exact (h (av.sub (.const b)) (fun _ hz => by
    rw [mem_disc, sub_zero]
    exact (mem_disc.mp (mv hz)).mono (by
      exact R.valid.tier.2.trans (le_trans (by norm_num : (1.1:ℝ) ≤ 2) (by fare)))))
      |>.congr (fun z _ => congrArg _ (q (v z)))

def hand (i : Mark) := R.lab 1 i.1
def bearing (i : Mark) := i.2 - R.angle 1 (R.hand i)
def shape (i : Mark) (n : KS2) :=
  (R.knob (R.hand i / ftn)).1 (AxK.turn (R.bearing i) n)

lemma hand_lifts : Lifts R.hand := R.lab_lifts.comp LiftsOn.id.fst (fun _ _ => Set.mem_univ _)
lemma bearing_lifts : Lifts R.bearing :=
  LiftsOn.id.snd.sub (R.angle_lifts.comp R.hand_lifts (fun _ _ => Set.mem_univ _))

lemma shape_lifts : Lifts (Function.uncurry R.shape) :=
  R.picture.knows.lifts.fst.comp
    (((lifts_div R.hand_lifts _).comp LiftsOn.id.fst (fun _ _ => Set.mem_univ _)).pair
      (lifts_turn (R.bearing_lifts.comp LiftsOn.id.fst (fun _ _ => Set.mem_univ _))
        LiftsOn.id.snd))
    (fun _ _ => Set.mem_univ _)

lemma shape_reg (i) : RegularZ R.w (R.shape i) Set.univ :=
  ⟨R.shape_lifts.comp ((LiftsOn.const i).pair .id) (fun _ _ => Set.mem_univ _),
    fun _ _ _ a m => R.picture.knows.hol _ _ (turn_arc _ a) (fun _ hz => turn_ball _ (m hz))⟩

lemma hand_hol (i) : Hol R.hand (disc (2*R.k) i) :=
  (R.lab_hol .one _).comp Hol.id.fst (fun _ h => (mem_disc.mp h).fst)

lemma hand_disc {i j} (h : j ∈ disc (2*R.k) i) : R.hand j ∈ disc (2*R.k) (R.hand i) :=
  R.lab_mem .one .one (mem_disc.mp h).fst

lemma bearing_hol (i) : Hol R.bearing (disc (2*R.k) i) :=
  Hol.id.snd.sub ((R.angle_hol _ _).comp (R.hand_hol i) (fun _ h => R.hand_disc h))

lemma angle_disc {t u} (h : t ∈ disc (2*R.k) u) :
    R.angle 1 t ∈ disc (2*R.k) (R.angle 1 u) := by
  rw [mem_disc]
  refine ((R.angle_err .one t).high (by fare)).sub_trans
    (.sub_trans ?_ ((R.angle_err .one u).high (by fare)).sub_symm)
  rw [← mul_sub]
  exact (R.yaw_price.mul_high (mem_disc.mp h)).mono (by fare)

lemma bearing_disc {i j} (h : j ∈ disc (2*R.k) i) :
    R.bearing j ∈ disc (2*R.k) (R.bearing i) := by
  rw [mem_disc,bearing,bearing,sub_sub_sub_comm]
  exact (mem_disc.mp h).snd.sub (R.angle_disc (R.hand_disc h))

lemma shape_hol (i n) : Hol (fun j => R.shape j n) (disc (2*R.k) i) := by
  intro j a m
  refine arc_diag (fun z w => (R.knob (R.hand (j z)/ftn)).1
    (AxK.turn (R.bearing (j w)) n)) ?_ ?_
  · exact fun _ _ => R.shape_angle _ _ _ (R.bearing_hol i a m)
      (fun _ hz => R.bearing_disc (m hz))
  · intro w _
    exact (((R.picture.knows.bell _).regularZ R.valid).hol _ (Set.mem_univ _)
      (R.hand_hol i a m) (fun _ hz => R.hand_disc (m hz))).fst

lemma shape_price (i n) : Price (2*life-R.fee) (R.shape i n) := R.knob_shape _ _
lemma shape_neg (i n) : R.shape i (-n) = R.shape i n := by
  rw [shape,turn_minus]
  exact R.inside.neat.evenK ..

lemma hand_cycle {z} (hz : IntK z) (i) :
    R.hand (i + R.cycle z) = R.hand i + K.pi*z :=
  R.lab_period .one _ _ hz

lemma bearing_cycle {z} (hz : IntK z) (i) :
    R.bearing (i + R.cycle z) = R.bearing i := by
  rw [bearing, R.hand_cycle hz, R.angle_period _ _ _ hz]
  exact add_sub_add_right_eq_sub ..

lemma shape_cycle {z} (hz : IntK z) (i n) :
    R.shape (i + R.cycle z) n = R.shape i n := by
  rw [shape, R.hand_cycle hz, R.bearing_cycle hz]
  exact congrArg Prod.fst ((R.picture.knows.bell _).period _ _ hz)

lemma shape_turn (i t n) :
    R.shape (i + (0, t)) n = R.shape i (AxK.turn t n) := by
  simp only [shape,bearing,hand,Prod.fst_add,Prod.snd_add,add_zero]
  rw [add_sub_right_comm, turn_sum]

/-! ## Induced frame -/

def slid (i : Mark) (T : K) : Mark := (i.1 + ftn*T,i.2)
def stampT (i T) := R.hand (slid i T) / ftn
def phaseT (i T) := R.bearing (slid i T)
def loadT (i T) := R.tick (R.hand (slid i T))
def screw (i T) := Kin.frameAt false (R.stampT i) (R.phaseT i) T
def bezel (i T) := (R.screw i T).knob (R.knob (R.stampT i T))

lemma slid_hol (i) {S} : Hol (slid i) S :=
  ((Hol.const _).add ((Hol.const _).mul .id)).pair (.const _)

lemma slid_lifts (i) : Lifts (slid i) :=
  ((LiftsOn.const _).add ((LiftsOn.const _).mul .id)).pair (.const _)

lemma slid_wide (i T) : Set.MapsTo (slid i) (disc (2*R.k-life) T) (disc (2*R.k) (slid i T)) := by
  intro u h
  rw [mem_disc, slid, slid, Prod.mk_sub_mk, add_sub_add_left_eq_sub, sub_self, ← mul_sub]
  exact (((Price.mon life).mul_high (mem_disc.mp h)).mono (by rarith)).pair .zero

lemma slid_disc (i T) : Set.MapsTo (slid i) (disc 0 T) (disc (2*R.k) (slid i T)) :=
  (R.slid_wide i T).mono_left (disc_anti (by fare))

lemma face_time (i) : RegularZ 0 (fun T => (R.stampT i T, R.phaseT i T)) Set.univ := by
  have l := (lifts_div R.hand_lifts ftn).pair R.bearing_lifts
  refine ⟨(l.comp (slid_lifts i) (fun _ _ => Set.mem_univ _)).mono (Set.subset_univ _),
    fun T _ => ?_⟩
  have a : Hol (fun j => R.hand j / ftn) (disc (2*R.k) (slid i T)) :=
    fun _ a m => arc_div (R.hand_hol _ a m) _
  exact (a.pair (R.bearing_hol _)).comp (slid_hol i) (R.slid_disc i T)

lemma has_time (i T) :
    HasDifZ (fun u => R.hand (slid i u)) T 1 (ftn / R.loadT i T) := by
  have h : HasDifZ (fun u => i.1 + ftn*u) T 1 ftn := by
    simpa using (HasDifZ.const (i.1)).add
      ((HasDifZ.id (x := T) (v := 1)).const_smul ftn)
  rw [loadT,hand,← R.dif_lab]
  exact (R.lab_at _).hasDifZ_comp h

lemma stamp_dif (i T) : difZ (R.stampT i) T 1 = (R.loadT i T)⁻¹ := by
  have e : R.stampT i = fun u => ftn⁻¹ • R.hand (slid i u) :=
    funext (fun _ => div_eq_inv_mul ..)
  rw [e, ((R.has_time i T).const_smul ftn⁻¹).difZ, smul_eq_mul, ← mul_div_assoc,
    inv_mul_cancel₀ (mon_pos _).ne', one_div]

lemma phase_dif (i T) : difZ (R.phaseT i) T 1 =
    -(R.turn (R.hand (slid i T)) + R.offset) * ftn / R.loadT i T := by
  have h := ((HasDifZ.const i.2).sub ((R.angle_at _).hasDifZ_comp (R.has_time i T))).difZ
  refine h.trans ?_
  rw [R.dif_angle]
  ring

lemma bezel_shape (i T) : (R.bezel i T).1 = R.shape (slid i T) := rfl

lemma bezel_rates (i T) : (R.bezel i T).2 = (1,-R.offset*ftn/R.loadT i T) := by
  refine Prod.ext ?_ ?_
  · change difZ _ _ _ * R.loadT i T = 1
    rw [R.stamp_dif, loadT, inv_mul_cancel₀ (R.tick_price _).ne_zero]
  · change difZ _ _ _ * _ + difZ _ _ _ = -_ * _ / _
    rw [R.stamp_dif, R.phase_dif, turn,stampT]
    field_simp [(mon_pos _).ne']; ring

lemma screw_pos (i T) : 0 < (R.screw i T).lapse := by
  change 0 < difZ _ _ _
  rw [R.stamp_dif]
  exact inv_pos.mpr (positive (R.tick_one _))

lemma white (h : R.offset = 0) (i T) : Whitening R.pair.2 T (R.stampT i) (R.phaseT i) := by
  refine ⟨(R.face_time i).hol _ (Set.mem_univ _), fun u _ => ?_,
    fun t _ => R.stamp_dif i t, fun u _ => ?_⟩
  · rw [R.stamp_dif, R.phase_dif, h, add_zero,loadT]
    have a := R.tick_price (R.hand (slid i u))
    apply High.pair
    · rw [← one_div, div_sub' a.ne_zero, mul_one]
      simpa using (R.tick_one _).sub_symm.div a.low
    · exact ((((R.turn_price_small _).neg.mul_price (Price.mon life)).div a.low)).mono (by fare)
  · rw [R.phase_dif,h,add_zero,turn,neg_mul,div_mul_cancel₀ _ (mon_pos _).ne']
    rfl

lemma knob_hol (T) : Hol (fun u => (R.pair.2 u).2) (disc 0 T) := by
  have b := (R.picture.knows.bell (KSph.toSph 0)).regularZ R.valid
  intro u a m
  have c := b.hol (ftn*T) (Set.mem_univ _) ((Arc.const ftn).mul a) (fun z hz => by
    change High (2*R.k) _
    rw [← mul_sub]
    exact ((Price.mon life).mul_high (mem_disc.mp (m hz))).mono (by fare))
  simp only [mul_div_cancel_left₀ _ (mon_pos _).ne'] at c
  exact c.snd

open Filter

def dance (i : Mark) := spinTime (R.stampT i) (R.phaseT i)

lemma dance_eq (i x) :
    R.dance i x = ktx (R.now i x / ftn) (turntable (R.phi i x) *ᵥ ksp x) := by
  rw [dance,spinTime,ksp_rot]; rfl

lemma pose_dance (i) (hx : x ∈ Kin.cabin) :
    R.pose i =ᶠ[nhdsZ x] R.dance i := by
  have H := R.cabin_hoop hx
  filter_upwards [disc_mem_nhdsZ (0:ℝ)] with y hy
  have b : y ∈ R.box 0 0 x := H.box0 (by rw [neg_zero]; exact hy)
  have h := H.box_rad b
  rw [neg_zero] at h
  have t := (abs_lt.mp (h.abs_lt ExactPrice.one.low)).2.le
  rw [abs_one] at t
  have l : srad y ≤ 5 := by linear_combination t + hx.2
  have Y := H.box_hoop b
  rw [pose,mount, Y.scale_one l, one_smul, tip, Y.range_one l,
    latch_zero (l.trans (by norm_num)), zero_smul, neg_zero, Tip.pinion_zero, one_mul, dance_eq]

lemma now_eq {A : Type} {f g : KV 4 → A} (e : f =ᶠ[nhdsZ x] g) : f x = g x :=
  mem_of_mem_nhdsZ (S := {y | f y = g y}) (x := x) e

lemma dance_reading (i) (hx : x ∈ Kin.cabin) :
    R.reading i x = gpull (R.dance i) R.cabin x := by
  have e := R.pose_dance i hx
  have h := (R.cabin_hoop hx).pose_at i
  have j : R.stile i x = Cal.Jac (R.dance i) x := by
    ext
    rw [stile,jac_apply h,jac_apply (h.congr e), difZ_congr e]
  have t : R.pose i x = R.dance i x := now_eq e
  rw [reading_eq,j,t]; rfl

lemma pose_face (i T n) :
    R.pose i (face T n) = face (R.stampT i T) (AxK.turn (R.phaseT i T) n) := by
  have e : R.pose i (face T n) = _ := now_eq (R.pose_dance i (face_cabin T n))
  rw [e,dance_eq,face,ksp_ktx,Matrix.mulVec_smul,face,point_turn]; rfl

lemma trace_reading [GaussTheory] (h : R.offset = 0) {r : Reader}
    (g : ∀ j, GoodTest (r.test j)) (i T) :
    traceJets R.w r (R.reading i) T =
      rawJets R.w r R.pair (R.stampT i T) (R.phaseT i T) :=
  (gaussLocal R.wpos).trace_eq g (R.white h i T) (R.knob_hol _) (R.cabin_booth _)
    (R.reading_booth i T) (fun _ hx _ => R.dance_reading i hx.1)

lemma pose_reg (i) : RegularZ R.w (R.pose i) Kin.cabin := by
  refine ⟨(R.pose_lifts i).mono R.tray_yard, fun x hx => ?_⟩
  have H := R.cabin_hoop hx
  exact (H.pose_hol i).mono (fun _ hy => H.box0 (disc_anti (by fare) hy))

lemma warp (i T) : Kin.Warp (R.screw i T) (R.pose i) := by
  refine ⟨((R.pose_reg i).mono (by rintro _ ⟨n,rfl⟩; exact face_cabin ..)).smoothZ,
    R.screw_pos i T, ?_, R.stampT i, R.phaseT i,
    ((R.face_time i).mono (Set.subset_univ _)).smoothZ, rfl,
    Eventually.of_forall (R.pose_face i)⟩
  exact fun n => positive ((R.cabin_hoop (face_cabin T n)).stile_det i)

/-- Both exact laws on the screen in the reading frame. -/
lemma screen_laws (i T) :
    Kin.gap R.q (R.reading i) (R.bezel i T) T = 0 ∧
    Kin.msg R.q (R.reading i) (R.bezel i T) T = 0 := by
  have w : Kin.Warps (R.screw i T).T (R.pose i) R.cabin (R.reading i) :=
    fun _ => Eventually.of_forall fun _ => rfl
  have h := (Kin.atPilot R.worthy.toShape).warp (a := R.knob (R.screw i T).t)
    (R.warp i T) w (R.cabin_skin _) (R.shape_regular _).smoothZ
  constructor
  · funext n
    have e (t n) : Kin.gap R.q R.cabin (R.knob t) t n = 0 := R.inside.fits t n
    exact (h.1 n).trans (by rw [e,mul_zero,zero_mul]; rfl)
  · have e (t) : Kin.msg R.q R.cabin (R.knob t) t = 0 := congrFun R.clean.2 t
    exact h.2.trans (by
      rw [e]
      exact Prod.ext (funext fun _ => mul_zero _) rfl)

end Shuttle

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Bridge
