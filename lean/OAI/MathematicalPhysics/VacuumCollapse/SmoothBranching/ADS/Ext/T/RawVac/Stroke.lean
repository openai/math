module

public import Mathlib.RingTheory.Derivation.Basic
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.RawVac.Rhythm
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Luma.PatchAlchemy
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.RawVac.Tempo

/-!
# Differential ring of waveforms

Phase and spatial derivatives. We verify closure under derivatives
and the price gains for the derivatives adapted to angular winding
(ADS discussion of sharp classes).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.RawVac

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open scoped Band Tempo

open ZoomCalc
open scoped Matrix ComplexConjugate
open Filter

variable [Request] [Design] [Block] [Radii.Spec]

section Arts
omit [Radii.Spec]

private def mirror : KC →ₗ[K] KC where
  toFun := conj
  map_add' := map_add _
  map_smul' a b := by simp [KC.smul_def]

theorem arts [FourierTheory] : Arts where
  const := Luma.Trig.const
  add := Luma.Trig.add
  mul := Luma.Trig.cmul
  cj h := h.linear mirror
  wave k := .wave (freq_int k) ((Luma.limited_lattice (freq_int k)).mpr ⟨k,rfl⟩)
  closed h g := .limit fun p =>
    let ⟨n,hn⟩ := (g p).exists
    ⟨_, h n, fun ψ => (hn ψ).sub_symm⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.T.RawVac.arts
end Arts

lemma wind_int : CartInt (Round.wind : KV 2) := integer.mpr Round.wind_int
@[tune_rule] lemma wind_price : Price (- (3*τVal)) (Round.wind : KV 2) :=
  fun i => (Round.wind_exact i).price.mono (by tune_time)

variable [Arts]
namespace R

local notation "Spot" => KV 2 × KV 2

def raw (x : R) (a : Spot) : KC := x a.1 a.2

section
omit [Radii.Spec] [Arts]

private lemma slope : 2*τVal ≤ 3*τVal := by tune_time

lemma zone_stable {Z Y : KV 2} (hz : Z ∈ collar)
    (hy : Y ∈ disc (3*τVal) Z) : Y ∈ collar :=
  Zone.thick hz ((mem_disc.mp hy).price.mono (by tune_time))

end

variable [FourierTheory] [ElemTheory] [ArcTheory]

lemma hol_panel (x : R) (Z ψ) :
    Hol x.raw (disc (3*τVal) Z ×ˢ disc 0 ψ) := by
  by_cases hz : Z ∈ collar
  · exact (x.reg collar).hol_box wind_int slope wind_price (Zone.core hz) (fun _ => zone_stable hz) ψ
  · refine (Hol.const 0).congr fun a ha =>
      (congrFun (x.off (fun g => hz (zone_stable g ((mem_disc.mp ha.1).sub_symm)))) a.2).symm

lemma hol_sheet (x : R) (Z ψ) : Hol (fun Y => x Y ψ) (disc (3*τVal) Z) :=
  fun _ h m => x.hol_panel Z ψ (h.pair (.const _)) fun _ ht => ⟨m ht,mem_disc_self⟩

lemma at_sheet (x : R) (Z ψ) : HolAt (fun Y => x Y ψ) Z := ⟨_,x.hol_sheet Z ψ⟩

lemma hol_raw (x : R) (a) : Hol x.raw (disc (3*τVal) a) :=
  (x.hol_panel a.1 a.2).mono (by
    rw [disc_prod]
    exact Set.prod_mono_right (fun _ h => (mem_disc.mp h).mono (by tune_time)))

lemma at_raw (x : R) (a) : HolAt x.raw a := ⟨_, x.hol_raw a⟩

lemma slice_mer (x : R) (Z ψ v) :
    difZ x.raw (Z,ψ) (v,0) = difZ (fun Y => x Y ψ) Z v :=
  (((HasDifZ.id (x := Z) (v := v)).pair (.const ψ)).comp (x.at_raw _)).difZ.symm

lemma slice_phase (x : R) (Z ψ v) :
    difZ x.raw (Z,ψ) (0,v) = difZ (x Z) ψ v :=
  (((HasDifZ.const Z).pair .id).comp (x.at_raw _)).difZ.symm

private lemma lifts_dif (x : R) (v : Spot) :
    LiftsOn (fun a => difZ x.raw a v) (collar ×ˢ Set.univ) := by
  obtain ⟨p,hp⟩ := exists_price x
  obtain ⟨q,hq⟩ := exists_price v
  have hl : LiftsOn x.raw (collar ×ˢ Set.univ) := x.form.lifts
  apply LiftsOn.limit
  intro r
  obtain ⟨s,h⟩ := exists_gt (max (3*τVal-q) (r-p-2*(q-3*τVal)))
  have d := (Price.mon s).smul hq
  have m a : a + mon s • v ∈ disc (3*τVal) a :=
    add_mem_disc (d.high (by linarith [(le_max_left ..).trans_lt h]))
  refine ⟨_, (LiftsOn.const (mon (-s))).smul
    ((hl.comp (LiftsOn.id.add (.const (mon s • v))) (fun a ha =>
      ⟨zone_stable ha.1 ((mem_disc.mp (m a)).fst),trivial⟩)).sub hl), fun a _ => ?_⟩
  have e := (Price.mon (-s)).smul ((x.hol_raw a).price_sub_difZ_disc
    (fun b _ => hp b.1 b.2) (m a) (by simpa using d))
  rw [add_sub_cancel_left, (x.at_raw a).difZ_dir_smul] at e
  rw [smul_sub, smul_smul, ← mon_add, neg_add_cancel, mon_zero, one_smul] at e
  exact e.mono (by linarith [(le_max_right ..).trans_lt h])

private lemma price_dif {p q} {v : Spot} {x : R} (h : Price p x) (g : Price q v) (a) :
    Price (p+q-3*τVal) (difZ x.raw a v) :=
  (x.hol_raw a).price_difZ_disc (fun b _ => h b.1 b.2) mem_disc_self g

variable [IntegrationTheory]

private def slash (v : Spot) (x : R) : R where
  toFun Z ψ := difZ x.raw (Z,ψ) v
  form := {
    lifts := x.lifts_dif v
    reg := by
      have m := (x.reg collar).dif_mer wind_int
        ⟨_, fun _ h => fun _ => zone_stable h⟩ (fun _ _ _ => x.at_sheet ..) v.1
      refine (m.add ((x.reg collar).dif v.2)).congr fun Z _ => funext fun ψ => ?_
      beta_reduce
      rw [← slice_mer, ← slice_phase, ← (x.at_raw _).difZ_dir_add]
      simp
    bounded :=
      let ⟨_,h⟩ := exists_price x
      let ⟨_,g⟩ := exists_price v
      ⟨_,fun _ _ _ => price_dif h g _⟩ }
  off {Z} hz := by
    funext ψ
    apply HasDifZ.difZ
    apply (HasDifZ.const 0).congr
    filter_upwards [disc_mem_nhdsZ (3*τVal)] with a ha
    exact (congrFun (x.off (fun h => hz (zone_stable h (mem_disc.mp ha).fst.sub_symm))) a.2).symm

private lemma slash_mul (v) (x y) :
    slash v (x*y) = slash v x * y + x * slash v y :=
  ext fun Z _ ψ => (x.at_raw (Z,ψ)).difZ_mul (y.at_raw _) v

private lemma slash_c (v) (a) : slash v (c a) = 0 := by
  apply ext
  intro Z hz ψ
  show difZ _ (Z,ψ) v = 0
  apply HasDifZ.difZ
  apply (HasDifZ.const a).congr
  filter_upwards [disc_mem_nhdsZ (3*τVal)] with b hb
  exact (c_apply _ (zone_stable hz (mem_disc.mp hb).fst) b.2).symm

/-- Constant directional derivative on the product. -/
@[no_expose] def stroke (v : Spot) : Derivation KC R R where
  toFun := slash v
  map_add' x y := ext fun Z _ ψ => (x.at_raw (Z,ψ)).difZ_add (y.at_raw _) v
  map_smul' a x := show slash v (c a * x) = _ by rw [slash_mul, slash_c, zero_mul, zero_add]; rfl
  map_one_eq_zero' := slash_c v 1
  leibniz' x y := by
    rw [smul_eq_mul, smul_eq_mul, add_comm, mul_comm y]
    exact slash_mul v x y

lemma stroke_apply (v) (x : R) (Z ψ) :
    stroke v x Z ψ = difZ x.raw (Z,ψ) v := Eq.refl _

lemma stroke_comm (u v) (x : R) :
    stroke u (stroke v x) = stroke v (stroke u x) :=
  ext fun Z _ ψ => (x.at_raw (Z,ψ)).difZ_comm u v

variable {x y : R} {k : Note} {p q : ℝ}

/-- Link to the external differential calculus. -/
lemma has_raw (x : R) (a v) : HasDifZ x.raw a v (stroke v x a.1 a.2) :=
  (x.at_raw a).hasDifZ v

lemma stroke_add (x : R) (u v) : stroke (u+v) x = stroke u x + stroke v x :=
  ext fun Z _ ψ => (x.at_raw (Z,ψ)).difZ_dir_add u v

lemma stroke_smul (x : R) (t : K) (v) : stroke (t • v) x = t • stroke v x :=
  ext fun Z _ ψ => by rw [smulK_apply]; exact (x.at_raw (Z,ψ)).difZ_dir_smul t v

@[simp] lemma stroke_c (a v) : stroke v (c a) = 0 := slash_c ..
@[simp] lemma stroke_r (a v) : stroke v (r a) = 0 := stroke_c ..

/-- Direction dependence. -/
def spread (x : R) : (Spot) →ₗ[K] R where
  toFun v := stroke v x
  map_add' := stroke_add x
  map_smul' := stroke_smul x

@[tune_rule] lemma price_stroke {v : Spot} (h : Price p x) (g : Price q v) :
    Price (p+q-3*τVal) (stroke v x) :=
  fun Z ψ => price_dif h g (Z,ψ)

@[tune_rule] lemma arc_stroke {v : K → Spot} {x : K → R} (hv : Arc v) (hx : Arc x) :
    Arc (fun t => stroke (v t) (x t)) := by
  intro Z ψ
  refine arc_diag (fun t s => stroke (v s) (x t) Z ψ) (fun t _ => ?_) (fun s _ => ?_)
  · exact hv.linear ((x t).at_raw (Z,ψ)).difZLinear
  · exact arc_of_limZ (.of_forall fun _ =>
      (Arc.const _).smul ((hx _ _).sub (hx Z ψ))) fun t _ =>
        ((x t).has_raw (Z,ψ) (v s)).limZ

lemma stroke_cj (v) (x : R) : stroke v (conj x) = conj (stroke v x) :=
  ext fun Z _ ψ => ((x.has_raw (Z,ψ) v).linear mirror).difZ

lemma stroke_coord (v : Spot) (i) : stroke v (coord i) = r (v.1 i) := by
  apply ext
  intro Z hz ψ
  rw [r_apply _ hz, stroke_apply]
  apply HasDifZ.difZ
  refine ((HasDifZ.id.fst.apply i).linear (Algebra.linearMap K KC)).congr ?_
  filter_upwards [disc_mem_nhdsZ (3*τVal)] with b hb
  exact (coord_apply i (zone_stable hz (mem_disc.mp hb).fst) b.2).symm

@[tune_rule] lemma Thin.stroke (h : Thin x) (v) : Thin (stroke v x) := by
  intro Z hz
  funext ψ
  rw [stroke_apply]
  apply HasDifZ.difZ
  apply (HasDifZ.const 0).congr
  filter_upwards [disc_mem_nhdsZ (2*τVal)] with b hb
  exact (congrFun (h (fun a => hz (Zone.ring_thick a (mem_disc.mp hb).fst.price.sub_symm))) b.2).symm

omit [Radii.Spec] [Arts] [FourierTheory] [ElemTheory] [ArcTheory] [IntegrationTheory] in
private def flipSpot (rev : Bool) : (Spot) →ₗ[K] Spot where
  toFun a := (turnM rev a.1, turnP rev a.2)
  map_add' a b := Prod.ext
    (funext fun i => by simp [turnM_apply, mul_add])
    (by cases rev <;> simp [turnP, add_comm])
  map_smul' c a := Prod.ext
    (funext fun i => by simp [turnM_apply, mul_left_comm])
    (by cases rev <;> simp [turnP])

lemma Echo.stroke {rev b ε : Bool} (h : Echo rev b x) {v : Spot}
    (e : (turnM rev v.1, turnP rev v.2) = (tone ε : K) • v) :
    Echo rev (ε ^^ b) (stroke v x) := by
  intro Z ψ
  have hf := (HasDifZ.id (x := (Z,ψ)) (v := v)).linear (flipSpot rev)
  rw [show flipSpot rev v = _ from e] at hf
  have g := (hf.comp (x.at_raw _)).difZ
  rw [← stroke_apply, stroke_smul, smulK_apply, KC.smul_def, tone_ofK] at g
  rw [show (fun a => x.raw (flipSpot rev a)) = fun a => tone b * mirror (x.raw a) from
    funext fun a => h a.1 a.2,
    ((HasDifZ.const (tone b)).mul ((x.has_raw _ v).linear mirror)).difZ] at g
  rw [zero_mul, zero_add] at g
  rw [tone_xor, mul_assoc]
  exact (by rw [g, ← mul_assoc, tone_sq, one_mul] : _ =
    tone ε * (tone b * mirror (R.stroke v x Z ψ)))

@[tune_rule] lemma Chord.stroke (h : Chord k x) (v) : Chord k (stroke v x) := by
  intro Z ψ
  let f (a : Spot) := (a.1, ψ + a.2)
  have hf : HasDifZ f (Z,0) v v :=
    HasDifZ.id.fst.pair (by
      simpa using (HasDifZ.const ψ).add (HasDifZ.id (x := (Z,0)) (v := v)).snd)
  have g := (hf.comp (x.at_raw _)).difZ
  rw [show f (Z,0) = (Z,ψ) by simp [f], show (fun a => x.raw (f a)) =
    (fun a => waveZ (castFreq k) ψ * x.raw a) from funext fun a => by
      rw [raw, raw, h, h a.1 a.2]
      simp [f, waveZ_add_right, mul_assoc],
    ((HasDifZ.const _).mul (x.has_raw _ v)).difZ, zero_mul, zero_add] at g
  exact g.symm

lemma note_stroke (x : R) (v k) :
    note k (stroke v x) = stroke v (note k x) :=
  let ⟨q,h⟩ := exists_price v
  commute (map_add _) (q-3*τVal) (fun g => (price_stroke g h).mono (by linarith))
    (fun g => g.stroke v) k x

/-! ## Vertical directions -/

/-- Infinitesimal phase translation (argument in radians). -/
def beat (u : KV 2) : Spot := (0, (2*K.pi)⁻¹ • u)

lemma price_beat {u : KV 2} (h : Price p x) (g : Price q u) :
    Price (p+q) (stroke (beat u) x) := by
  intro Z ψ
  rw [stroke_apply, beat, slice_phase]
  have : Price q ((2*K.pi)⁻¹ • u) := by zprice [g]
  simpa using ((x.trig Z).hol ψ).price_difZ_disc (fun _ _ => h _ _) mem_disc_self this

lemma Echo.beat {v b : Bool} (h : Echo v b x) (u) :
    Echo v (v ^^ b) (R.stroke (beat u) x) := by
  apply h.stroke
  apply Prod.ext
  · funext i; simp [turnM_apply, R.beat]
  · cases v <;> simp [turnP]

omit [Radii.Spec] [Arts] [FourierTheory] [ArcTheory] [IntegrationTheory] in
private lemma beat_wave (k ψ u : KV 2) :
    HasDifZ (waveZ k) ψ (beat u).2 (KC.I * KC.ofK (k ⬝ᵥ u) * waveZ k ψ) := by
  have h : HasDifZ (pairZ k) ψ (beat u).2 (k ⬝ᵥ (beat u).2) := by
    simp [funext (pairZ_pi k)]
    have g i : HasDifZ (fun x => k i * x i) ψ (beat u).2 (k i * (beat u).2 i) := by
      simpa using (HasDifZ.const (k i)).mul ((HasDifZ.id (x := ψ) (v := (beat u).2)).apply i)
    exact (g 0).add (g 1)
  unfold waveZ
  convert h.wave using 1
  rw [show (beat u).2 = (2*K.pi)⁻¹ • u from rfl,
    dotProduct_smul, smul_eq_mul, KC.ofK_mul, KC.ofK_inv, KC.ofK_mul]
  have : KC.ofK K.pi ≠ 0 := by zprice []
  norm_num
  field_simp

lemma Chord.beat (h : Chord k x) (u : KV 2) :
    R.stroke (beat u) x = c (KC.I * KC.ofK (castFreq k ⬝ᵥ u)) * x := by
  apply ext
  intro Z hz ψ
  have e := ((beat_wave (castFreq k) ψ u).mul (.const (x Z 0))).difZ
  rw [mul_zero, add_zero, mul_assoc, ← h Z ψ, ← funext (h Z)] at e
  rw [stroke_apply, R.beat, slice_phase, mul_apply, c_apply _ hz]
  exact e

lemma Chord.calm (h : Chord 0 x) (u : KV 2) :
    R.stroke (R.beat u) x = 0 := by simp [h.beat]

/-! ## Horizontal directions -/

/-- Unit direction. -/
def tip (a : Fin 2) : KV 2 := Pi.single a 1

/-- Partial derivative. -/
def dz (a : Fin 2) := stroke (tip a,0)

omit [Radii.Spec] [Arts] [FourierTheory] [ElemTheory] [ArcTheory] [IntegrationTheory] in
@[tune_rule] lemma price_tip (a) : Price 0 (tip a) := by
  intro i; rw [tip, Pi.single_apply]; split
  · exact .one
  · exact .zero

@[tune_rule]
lemma price_dz (h : Price p x) (a) : Price (p-3*τVal) (dz a x) := by
  simpa [dz] using price_stroke h (show Price 0 (tip a, (0 : KV 2)) from ⟨price_tip a,.zero⟩)

lemma dz_apply (a) (x : R) (Z ψ) :
    dz a x Z ψ = difZ (fun Y => x Y ψ) Z (tip a) := x.slice_mer ..

lemma note_dz (a) (x : R) (k) : note k (dz a x) = dz a (note k x) := note_stroke ..

@[simp] lemma dz_c (a z) : dz a (c z) = 0 := stroke_c ..
@[simp] lemma dz_r (a z) : dz a (r z) = 0 := stroke_r ..

lemma dz_cj (a) (x : R) : dz a (conj x) = conj (dz a x) := stroke_cj ..

lemma dz_comm (a b) (x : R) : dz a (dz b x) = dz b (dz a x) := stroke_comm ..

lemma dz_coord (a b) : dz a (coord b) = if b = a then 1 else 0 := by
  simp [dz, stroke_coord, tip, Pi.single_apply, apply_ite r]

@[tune_rule +contrast] lemma contrast_dz (h : Price p (x-y)) (a) :
    Price (p-3*τVal) (dz a x - dz a y) := by rw [← map_sub]; exact price_dz h a

@[tune_rule] lemma arc_dz {f : K → R} (h : Arc f) (a) : Arc (fun t => dz a (f t)) :=
  arc_stroke (.const _) h

@[tune_rule] lemma Chord.dz (h : Chord k x) (a) : Chord k (dz a x) := h.stroke _
@[tune_rule] lemma Thin.dz (h : Thin x) (a) : Thin (dz a x) := h.stroke _

@[tune_rule] lemma Echo.dz {v b : Bool} (h : Echo v b x) (a) :
    Echo v (tint v a ^^ b) (dz a x) := by
  apply h.stroke
  apply Prod.ext
  · funext i
    by_cases hi : i = a <;> simp [turnM_apply, tip, hi]
  · simp [turnP]

/-! ## Winding-adapted derivative -/

section
omit [FourierTheory] [ElemTheory] [IntegrationTheory]

/-- Angular form. -/
def angle (i : Fin 2) : R := ![-coord 1, coord 0] i * Ring.inverse sq

@[tune_rule] lemma price_angle (i) : Price 0 (angle i) := by
  fin_cases i <;> simp [angle] <;> tune_price [bright_sq.inverse.price] <;> tune_time

@[tune_rule] lemma chord_angle (i) : Chord 0 (angle i) := by
  have e := stationary.mpr ((stationary.mp Chord.sq).inverse bright_sq)
  fin_cases i <;> simp [angle] <;> tune_play [e]

@[tune_rule] lemma echo_angle (v i) : Echo v (v ^^ tint v i) (angle i) := by
  have e := (Echo.sq (v := v)).inverse bright_sq
  fin_cases i <;> simp [angle] <;> tune_play [e]

@[simp] lemma cj_angle (i) : conj (angle i) = angle i := (echo_angle false i).real

lemma angle_apply (i) {Z} (hz : Z ∈ collar) (ψ) :
    angle i Z ψ = KC.ofK (Luma.cross Z (tip i) / Luma.radius Z ^ 2) := by
  rw [angle, mul_apply, bright_sq.sample_inverse hz, sq_apply hz, Luma.sq_radius]
  fin_cases i <;> simp [Luma.cross, tip, hz, div_eq_mul_inv]

lemma angle_sq : ∑ i, angle i * angle i = Ring.inverse sq := by
  have h := Ring.mul_inverse_cancel _ bright_sq.unit
  rw [Fin.sum_univ_two]
  conv_lhs at h => lhs; rw [sq, Fin.sum_univ_two]
  simp [angle]
  linear_combination Ring.inverse sq * h

lemma price_angle_sq : Price τVal ((∑ i, angle i * angle i)-1) := by
  rw [angle_sq, ← Ring.inverse_one (M₀ := R)]
  exact bright_sq.diff .one (price_of fun _ hz _ => by
    simpa [hz,Luma.gap] using (Zone.gap hz).ofK)

end

omit [Radii.Spec] [Arts] [FourierTheory] [ElemTheory] [IntegrationTheory] [ArcTheory] in
lemma radius_exact {Z} (hz : Z ∈ collar) : ExactPrice 0 (Luma.radius Z) := by
  have pos : 0 < Z ⬝ᵥ Z := Shadows.zero.lt (Zone.length hz) zero_lt_one
  simpa [Luma.radius] using ((Zone.length hz).exactPrice one_ne_zero).sqrt pos.le

omit [FourierTheory] [ElemTheory] [IntegrationTheory] [ArcTheory] in
lemma hol_unwind (x : R) {Z} (hz : Z ∈ collar) (ψ) :
    Hol (fun Y => x Y (ψ - Luma.twist Round.wind (Luma.sweep Z Y))) (disc (2*τVal) Z) := by
  intro z ha m
  refine (x.curve (Zone.curve hz ha m).1 (ψ + Luma.turn Round.wind Z)).congr fun t ht => ?_
  have h := Luma.sweep_turn wind_int (radius_exact hz)
    ((mem_disc.mp (m ht)).mono (show 0 ≤ 2*τVal by tune_time))
  convert (x.periodic (z t) _ _ h).symm using 2
  abel

lemma unwind_price (h : Price p x) (a) :
    Price (p-2*τVal) (dz a x - angle a * stroke (beat Round.wind) x) := by
  apply price_of
  intro Z hz ψ
  let g (Y : KV 2) := (Y, ψ - Luma.twist Round.wind (Luma.sweep Z Y))
  let b := Luma.cross Z (tip a) / Luma.radius Z ^ 2
  have nh := ((Zone.length hz).exactPrice one_ne_zero).low.ne_zero
  have d : HasDifZ g Z (tip a) ((tip a,0) + (-b) • beat Round.wind) := by
    have dg := HasDifZ.id.pair ((HasDifZ.const ψ).sub
      (((Luma.hasDifZ_sweep nh (tip a)).mul (.const (2*K.pi)⁻¹)).smul (.const Round.wind)))
    simpa [g, Luma.twist, b, beat, div_eq_mul_inv, smul_smul] using dg
  have hp : Price (p-2*τVal) (difZ (fun Y => x.raw (g Y)) Z (tip a)) := by
    have hol : Hol (fun Y => x.raw (g Y)) (disc (2*τVal) Z) := x.hol_unwind hz ψ
    simpa using hol.price_difZ_disc (fun Y _ => h _ _) mem_disc_self (price_tip a)
  rw [(d.comp (x.at_raw _)).difZ, show g Z = (Z,ψ) by simp [g,Luma.sweep_self,Luma.twist],
    ← stroke_apply, stroke_add, stroke_smul, add_apply, smulK_apply, KC.smul_def, KC.ofK_neg,
    neg_mul, ← sub_eq_add_neg] at hp
  rw [sub_apply, mul_apply, angle_apply _ hz]
  exact hp

lemma Chord.drift (h : Chord k x) (a) (hp : Price p x) :
    Price (p-2*τVal)
      (R.dz a x - c (KC.I * KC.ofK (castFreq k ⬝ᵥ Round.wind)) * angle a * x) := by
  rw [mul_comm _ (angle _), mul_assoc, ← h.beat]
  exact unwind_price hp a

lemma calm_dz (h : Chord 0 x) (hp : Price p x) (a) :
    Price (p-2*τVal) (dz a x) := by simpa [h.calm] using unwind_price hp a

end R

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.RawVac
