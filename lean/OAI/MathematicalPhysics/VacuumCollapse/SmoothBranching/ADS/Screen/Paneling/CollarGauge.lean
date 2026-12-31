module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Paneling.CollarStencil

/-!
# Gauge covariance in the Gaussian frame

We work at the flat-reading level, so the bulk metric pulled
back by the Gaussian map is a free argument. We only apply
gauge covariance when it has Gaussian normal form on a lane.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Paneling

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

section

open ZoomCalc Kin Kin.Rock AxK Kiosk Tile Set Ext Kin.Slab StageFloor Filter
open Tram hiding tempo
open scoped Matrix

variable [Request] [Design] [Block]

/-! ## The infinitesimal Jacobian -/

section
variable [ArcTheory] {φ : K → Patch} {r : K} {x : KV 4} {V : Patch}

theorem jac_variation (h : HolAt (Function.uncurry φ) (r, x))
    (hv : ∀ᶠ y in nhdsZ x, HasDifZ (fun t => φ t y) r 1 (V y)) :
    HasDifZ (fun t => Cal.Jac (φ t) x) r 1 (Cal.Jac V x) :=
  hasDifZ_pi_iff.mpr fun i => hasDifZ_pi_iff.mpr fun j =>
    mixed (h.apply i) (d := fun y => V y i) (hv.mono fun _ g => g.apply i) (Pi.single j 1)

theorem jac_id (y : KV 4) :
    Cal.Jac (fun z => z) y = 1 :=
  HolAt.id.Jac_eqR fun v => by rw [Matrix.one_mulVec]; exact .id

theorem pull_id (g) :
    gpull (fun z => z) g = g := by
  funext y
  rw [gpull, jac_id, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one]

theorem pull_variation (h : HolAt (Function.uncurry φ) (r, x))
    (hv : ∀ᶠ y in nhdsZ x, HasDifZ (fun t => φ t y) r 1 (V y)) (eq : φ r = fun y => y)
    {g} (hg : HolAt g x) :
    HasDifZ (fun t => gpull (φ t) g x) r 1 (EE.Spot.lieCov V g x) := by
  have k := jac_variation h hv
  have d : HasDifZ (fun t => φ t x) r 1 (V x) := hv.choose_spec mem_disc_self
  have q : HolAt g (φ r x) := by rwa [eq]
  have e := (k.transposeZ.matMulZ (d.comp q)).matMulZ k
  simp only [eq, jac_id, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one] at e
  rw [lie hg, add_comm (difZ ..)]
  exact e

end

section
variable [AxK.Theory] [KGeom]
variable {p : Pilot} {W : Profile p} {v : ℝ} {t : K} {x : KV 4}

theorem Field.joint_at {A A' : Type} [Prices A] [Arcs A] [Reps A A'] {g}
    (h : Field W slot v (A := A) g) (hx : (t, x) ∈ (W.room slot).dom) :
    HolAt (Function.uncurry g) (t, x) := by
  let S := analytic (disc p.width (t, x))
  have l : S.Val Prod.fst := ⟨.fst .id, fun a => a.1.fst, fun e => congrArg _ e.2.2⟩
  have r : S.Val Prod.snd := ⟨.snd .id, fun a => a.1.snd, fun e => congrArg _ e.2.2⟩
  have m : S.Map slot Prod.fst := l.map fun _ e => by
    rw [delta_eq_disc]
    apply disc_subset ((delta_eq_disc ▸ hx.1.1) : t ∈ disc 0 0)
    exact disc_anti W.width.le (mem_disc.mp e).fst
  have j : slot.Map (W.room slot) (fun z => (z, x)) := {
    lifts := .pair .id (.const _)
    mem := fun _ e => ⟨⟨e, trivial⟩, hx.2⟩
    path := fun a => ⟨⟨a, W.hour.const trivial⟩, .const hx.2⟩
    sync := fun a => ⟨⟨a, W.hour.refl trivial⟩, rfl, hx.2⟩
  }
  have k := (W.hall slot).shift (j.comp m)
    (r.sub (.const x)) (fun _ e => (mem_disc.mp e).snd)
  simp only [add_sub_cancel] at k
  exact ⟨_, (h.comp k).hol⟩

theorem slip_joint {φ} (h : Slip (W.hall slot) v φ)
    (hx : (t, x) ∈ (W.room slot).dom) :
    HolAt (Function.uncurry φ) (t, x) := by
  have k := (Field.joint_at (g := fun z y => φ z y - y) h.small hx).add (HolAt.id.snd)
  simpa only [Function.uncurry, sub_add_cancel] using! k

end

/-! ## Turning the time and angle knobs -/

abbrev speed (f : K → K) (t : K) := difZ f t 1

def tickOver (a : K → K) (t : K) := t + a t
def incline (a : K → K) (t : K) := 1 + speed a t
def swirl (a b : K → K) := swing false (tickOver a) b

/-- Transforming the flat inputs by a small gauge action.
Leave the unused knob alone. -/
def turnOver (c : Pair) (a b : K → K) : Pair :=
  (gpull (swirl a b) c.1, fun t =>
    ((c.2 t).1, incline a t * dialL c.2 (tickOver a t),
      incline a t * dialV c.2 (tickOver a t) + speed b t))

def setTime (d : Dials) (a : K → K) :=
  -ave (fun t => late d (tickOver a t) + ftn * a t)

def setAngle (d : Dials) (a b : K → K) :=
  -ave (fun t => angle d (tickOver a t) + b t)

def offset (M : Marks) (d : Dials) (a b : K → K) :=
  unstep M (setTime d a) (setAngle d a b)

def swingField (α β : K → K) (x : KV 4) : KV 4 :=
  α (x 0) • dt + β (x 0) • axis x

theorem offset_zero (M d) :
    offset M d 0 0 = 0 := by
  have e : ave (angle d) = 0 := ave_slit _
  simp only [offset, setTime, setAngle, tickOver, Pi.zero_apply, add_zero, mul_zero, ave_late, e,
    neg_zero, unstep]
  funext i; fin_cases i <;> rfl

variable {X X' : Type} [Reps X X'] {S : Tile X} {p : Pilot} {W : Profile p}
variable {u v : ℝ} {a b : X → K → K} {i : X} {c : X → Pair}

variable [AxK.Theory]

theorem swirl_add (a b) :
    swirl a b = fun x => rotM (b (x 0)) *ᵥ x + a (x 0) • dt := by
  simp only [swirl, swing_add, tickOver, add_sub_cancel_left]; rfl

theorem swirl_zero :
    swirl 0 0 = fun x => x := by
  simp only [swirl_add, Pi.zero_apply, rotM_zero, Matrix.one_mulVec, zero_smul, add_zero]

theorem swirl_sub (a b x) :
    swirl a b x - x = (rotM (b (x 0)) - 1) *ᵥ ktx 0 (ksp x) + a (x 0) • dt := by
  have h : (rotM (b (x 0)) - 1) *ᵥ dt = 0 := by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec]
    exact sub_eq_zero.mpr (moveM_dt false _)
  rw [swirl_add, add_sub_right_comm, Rock.clock_eq, shiftT_eq_add_smul,
    Matrix.mulVec_add, Matrix.mulVec_smul, h, smul_zero, add_zero, Matrix.sub_mulVec,
    Matrix.one_mulVec]

variable [ArcTheory]

theorem turn_zero (d) : turnOver d 0 0 = d := by
  simp only [turnOver, swirl_zero, pull_id, incline, speed, tickOver, Pi.zero_apply, add_zero]
  simp only [show (0 : K → K) = fun _ => 0 from rfl, difZ_const, add_zero, one_mul]
  rfl

theorem wheel_sub {φ} (h : Price life φ) : Price life (rotM φ - 1) := by
  have e : Price life (φ - 0) := by rwa [sub_zero]
  simpa only [rotM_zero, sub_zero, add_zero] using
    ((hol_rotM 0).priceLip_disc (fun _ _ => price_rotM _)).price
      (e.high (by price [])) mem_disc_self e

structure Twirl (W : Profile p) (S : Tile X) (a b : X → K → K) : Prop where
  more : (W.desk S).Cell life (fun z => a z.1 z.2)
  shift : (W.desk S).Cell life (fun z => b z.1 z.2)

namespace Twirl

variable (G : Twirl W S a b)
include G

section
omit [AxK.Theory]

omit [ArcTheory] in
theorem map :
    (W.desk S).Map (W.desk S) (fun z => (z.1, tickOver (a z.1) z.2)) where
  lifts := (.pair (.fst .id) (.add (.snd .id) G.more.lifts))
  mem _ h := ⟨h.1, trivial⟩
  path h := ⟨h.1, circle_shift h.2 (G.more.arc h) (fun _ hz =>
    (G.more.price ((W.desk S).mem h hz)).high (by price [])) W.hi⟩
  sync e := ⟨e.1, by rw [tickOver, tickOver, G.more.eq e]; exact circle_sync e.2 _⟩

theorem slope :
    (W.desk S).Cell 0 (fun z => incline (a z.1) z.2) :=
  Cell.one.add ((G.more.speed W.hi).mono (by price []))

omit [ArcTheory] in
theorem ht (hi : i ∈ S.dom) (t) : HolAt (tickOver (a i)) t :=
  HolAt.id.add ((G.more.at_i hi).atZ t)

theorem d (hi : i ∈ S.dom) (t) :
    HasDifZ (tickOver (a i)) t 1 (incline (a i) t) :=
  HasDifZ.id.add (((G.more.at_i hi).atZ t).hasDifZ 1)

theorem tiny (hi : i ∈ S.dom) (t) :
    Price life (incline (a i) t - 1) := by
  rw [incline, add_sub_cancel_left]
  exact (G.more.speed W.hi).price (x := (i, t)) ⟨hi, trivial⟩

theorem unit (hi : i ∈ S.dom) (t) :
    ExactPrice 0 (incline (a i) t) := by zprice [G.tiny hi t]

variable [IntegrationTheory]

theorem cov (hi : i ∈ S.dom) {g : K → K} (h : W.hour.Val g) :
    (∫ᶻ t in 0..cycle, incline (a i) t * g (tickOver (a i) t)) = (∫ᶻ t in 0..cycle, g t) := by
  have m := G.more.at_i hi
  refine circle_subst h (.add .id m.lifts) (G.slope.at_i hi).lifts (G.d hi) ?_
  have e := m.per 0 1 IntK.one
  rw [mul_one, zero_add] at e
  rw [e, zero_add, add_comm]

theorem mean (hi : i ∈ S.dom) {g : K → K} (h : W.hour.Val g) :
    ave (fun t => incline (a i) t * g (tickOver (a i) t)) = ave g := by
  rw [ave, ave, G.cov hi h]

end

variable (B : Bright W S c)
local notation "turned" => (fun i => turnOver (c i) (a i) (b i))

include B in
theorem beat (hi : i ∈ S.dom) : Beat (turned i).2 := by
  let j := B.beat hi
  have g (t) :
      Price (life/2) (dialL (turned i).2 t - dialL (c i).2 0) := by
    let s := tickOver (a i) t
    change Price _ (incline _ t * dialL _ s - _)
    refine Price.sub_trans ?_ (j.sync s)
    rw [← sub_one_mul]
    zprice [G.tiny hi t, j.exactL s]
  refine ⟨fun t => ((g t).mono (by price [])).sub_trans (j.lapse 0),
    fun t => (g t).sub_trans (g 0).sub_symm, fun t =>
    (((G.unit hi t).price.mul (j.rate (tickOver (a i) t))).mono (by price [])).add
      ((G.shift.speed W.hi).price (x := (i, t)) ⟨hi, trivial⟩)⟩

variable [IntegrationTheory] [KmanTheory]

theorem slip : Slip (W.hall S) (life-p.width) (fun i => swirl (a i) (b i)) where
  pos := by price [W.thin]
  small := by
    simp only [swirl_sub]
    have k := (wheel.comp ((G.shift.mono (by price [])).to_spin)).sub (.const Price.one)
    have j := k.toVal.cell fun _ h => wheel_sub (G.shift.price h)
    let H := W.hall S
    refine (((j.comp H.clock).mulVec (.ktx .zero H.space)).add
      ((G.more.comp H.clock).smul (.const price_dt))).mono ?_
    change p.width + _ ≤ life + 0
    abel_nf; exact le_rfl

variable [SS.ToolsTheory]

include B

theorem bright : Bright W S turned where
  bulk :=
    ((G.slip.jac.transpose.matMul (B.bulk.comp G.slip.map)).matMul G.slip.jac).mono (by price [])
  sym {i} hi x hx := by
    have hy : swirl (a i) (b i) x ∈ cabin := by
      change srad _ ∈ Icc 3 4
      rw [swirl, srad_swing]; exact hx
    have j := both_symm (Cal.Jac (swirl (a i) (b i)) x)ᵀ (B.sym hi _ hy)
    rw [both, Matrix.transpose_transpose] at j
    exact j
  screen := by
    have g := (G.slope.smul (B.row.comp G.map)).mono (show 0 ≤ 0+0 by price [])
    have h := g.fst.pair (g.snd.add ((G.shift.speed W.hi).mono (by price [])))
    have e := B.screen.fst.pair (h.comp (W.hall S).clock)
    exact e
  beat hi := G.beat B hi

section
omit [SS.ToolsTheory] [KmanTheory]

theorem pace (hi : i ∈ S.dom) (t) :
    tempo (turned i).2 t = incline (a i) t * tempo (c i).2 (tickOver (a i) t) := by
  have h : ave (dialL (turned i).2) = ave (dialL (c i).2) := G.mean hi (B.L.at_i hi).toVal
  rw [tempo, tempo, h, ← mul_div_assoc]; rfl

theorem V (hi : i ∈ S.dom) :
    ave (dialV (turned i).2) = ave (dialV (c i).2) := by
  have h : ave (speed (b i)) = 0 := by
    rw [ave, ftc_cycle (G.shift.at_i hi).toVal ((G.shift.speed W.hi).at_i hi).lifts
      (fun t => ((G.shift.at_i hi).atZ t).hasDifZ 1), mul_zero]
  change ave (fun t => incline _ t * dialV (c i).2 (tickOver (a i) t) + speed _ t) = _
  rw [ave_add, h, add_zero]
  exact G.mean hi (B.V.at_i hi).toVal

theorem beta (hi : i ∈ S.dom) (t) :
    bias (turned i).2 t = incline (a i) t * bias (c i).2 (tickOver (a i) t) + speed (b i) t := by
  simp only [bias, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, G.V B hi, G.pace B hi]
  rw [mul_sub, mul_left_comm (incline ..) (ave ..), sub_add_eq_add_sub]; rfl
end

variable [GenericTheory]

omit B G [SS.ToolsTheory] [KmanTheory] [ArcTheory] [AxK.Theory] [GenericTheory] in
theorem of_mean {f g d : K → K} (fl : Lifts f) (gl : Lifts g)
    (m : ave f = 0) (fd : ∀ t, HasDifZ f t 1 (d t))
    (gd : ∀ t, HasDifZ g t 1 (d t)) (t) :
    f t = g t + -ave g := by
  have e : (fun y => f y - g y) = fun _ => f t - g t := by
    funext y
    apply sub_eq_zero.mp
    simpa only [integralZ_zero] using (ftc_box (LiftsOn.sub fl gl) (.const 0)
      (fun r => by simpa only [sub_self] using (fd r).sub (gd r)) t y).symm
  have h := congrArg ave e
  rw [ave_sub, m, ave_const, zero_sub] at h
  rw [h, add_sub_cancel]

theorem correct_ang (hi : i ∈ S.dom) (t) :
    angle (turned i).2 t =
    angle (c i).2 (tickOver (a i) t) + b i t + setAngle (c i).2 (a i) (b i) := by
  let T := G.bright B

  refine of_mean (T.turn.at_i hi).lifts (g := fun t =>
    angle (c i).2 (tickOver (a i) t) + b i t)
    (.add ((B.turn.comp G.map).at_i hi).lifts (G.shift.at_i hi).lifts)
    (ave_slit (bias (turned i).2)) (T.turn_hd hi) (fun r => ?_) t
  rw [G.beta B hi]
  have h := (B.turn.at_i hi).atZ (tickOver (a i) r)
  have k := (G.d hi r).comp h
  rw [h.difZ_eq_smul, (B.turn_hd hi _).difZ] at k
  exact k.add (((G.shift.at_i hi).atZ r).hasDifZ 1)

theorem correct_time (hi : i ∈ S.dom) (t) :
    clock (turned i).2 t =
    clock (c i).2 (tickOver (a i) t) + setTime (c i).2 (a i) := by
  let T := G.bright B
  suffices e : late (turned i).2 t =
      late (c i).2 (tickOver (a i) t) + ftn * a i t + setTime (c i).2 (a i) by
    rw [clock_late, clock_late, e, tickOver, mul_add]; abel
  refine of_mean (T.offset.at_i hi).lifts (g := fun t =>
    late (c i).2 (tickOver (a i) t) + ftn * a i t)
    (.add ((B.offset.comp G.map).at_i hi).lifts (.mul (.const _) (G.more.at_i hi).lifts))
    (ave_late (turned i).2) (T.late_hd hi) (fun r => ?_) t
  rw [G.pace B hi]
  have h := (B.offset.at_i hi).atZ (tickOver (a i) r)
  have k := (G.d hi r).comp h
  rw [h.difZ_eq_smul, (B.late_hd hi _).difZ] at k
  have g : HasDifZ (a i) r 1 (speed (a i) r) := ((G.more.at_i hi).atZ r).hasDifZ 1
  rw [show ftn * (_ * _ - 1) = incline (a i) r * (ftn * (tempo (c i).2 (tickOver (a i) r) - 1))
    + ftn * speed (a i) r from ?_]
  · exact k.add (g.const_smul _)
  · rw [incline]; ring

omit [KmanTheory] [SS.ToolsTheory]

omit B [AxK.Theory] in
theorem mean_cell {f g : X → K → K}
    (hf : (W.desk S).Cell 0 (fun z => f z.1 z.2)) (hz : ∀ i, ave (f i) = 0)
    (hg : (W.desk S).Cell life (fun z => g z.1 z.2)) :
    S.Cell life (fun i => -ave (fun t => f i (tickOver (a i) t) + g i t)) := by
  have cost i (hi : i ∈ S.dom) t : Price life (f i (tickOver (a i) t) - f i t) := by
    have e : Price life (tickOver (a i) t - t) := by
      rw [tickOver, add_sub_cancel_left]
      exact G.more.price (x := (i, t)) ⟨hi, trivial⟩
    have k := hf.at_i hi
    exact ((((k.scan t).mono (disc_anti (W.hi t))).priceLip_disc
      (fun _ _ => k.price trivial)).price (e.high (by price [])) mem_disc_self e).mono (by price [])
  have j := ((hf.comp G.map).sub hf).toVal.cell fun _ e => cost _ e.1 _
  refine ((j.add hg).ave).neg.congr fun i _ => ?_
  change -ave (fun t => (f i (tickOver (a i) t) - f i t) + g i t) = _
  rw [ave_add, ave_sub, hz, sub_zero, ave_add]

theorem offset_cell {N M} (L : Permit N M) :
    S.Cell 0 (fun i => offset M (c i).2 (a i) (b i)) := by
  have h := G.mean_cell (f := fun i => late (c i).2) (g := fun i t => ftn * a i t)
    (B.offset.mono (by price [])) (fun _ => ave_late _)
    (((Cell.const (Price.mon _)).mul G.more).mono (by price []))
  have k := G.mean_cell (f := fun i => angle (c i).2) B.turn (fun _ => ave_slit _) G.shift
  exact (L.unstep_cell h k).mono (by price [])

end Twirl
end

/-! ## Exact covariance -/

section

open ZoomCalc Kin Kin.Rock AxK Kiosk Tile Set Ext Kin.Slab StageFloor Filter
open Tram hiding tempo
open scoped Matrix

variable [Request] [Design] [Block]

variable [AxK.Theory]

/-- Composition law for lapse/spin/PA decals. -/
theorem thread (l v p q ψ φ t n) :
    (moveM false ψ * kick l v (face t n)) * loomM p q φ n =
      loomM (p*l) (p*v+q) (ψ+φ) (move false ψ n) := by
  simp only [loomM, frame_eq_kick _ _ t, ← Matrix.mul_assoc]
  rw [Matrix.mul_assoc (moveM _ _) (kick _ _ _) (kick _ _ _), kick_comp, moveM_kick, moveM_face,
    Matrix.mul_assoc _ (moveM _ _) (tang _), moveM_tang, ← Matrix.mul_assoc,
    rotM_add, ← Matrix.mul_assoc]
  rfl

theorem threadDecal (l v p q ψ φ t n τ) :
    both (moveM false ψ * kick l v (face t n)) (decal p q φ τ n) =
      decal (p*l) (p*v+q) (ψ+φ) τ (move false ψ n) := by
  change both _ (both _ (τ (move false (-φ) n))) = both _ (τ (move false _ _))
  rw [both_comp, thread, ← move_comp, neg_add_rev, neg_add_cancel_right]
  rfl

omit [AxK.Theory] in
theorem observe_average [IntegrationTheory] [ArcTheory]
    {A C : K → Spectrum} (g : spinner.Val A) {Q φ}
    (h : ∀ z, C z = Spectrum.observe Q (A (φ+z))) :
    rev⁻¹ • (∫ᶻ z in 0..rev, C z) =
      Spectrum.observe Q (rev⁻¹ • ∫ᶻ z in 0..rev, A z) := by
  have e := circle_subst g (.add (.const φ) .id) (.const 1)
    (fun z => by
      simpa only [zero_add] using (HasDifZ.const φ).add (HasDifZ.id (x := z) (v := 1)))
    (R := rev) (by rw [add_zero])
  simp only [one_smul] at e
  change _ = Spectrum.observeL Q _
  rw [← e, map_smul, map_integralZ]
  exact congrArg (rev⁻¹ • ·) (integralZ_congr' (fun z _ => h z))

namespace Twirl

variable [ArcTheory]

variable {N : Panel} {M : Marks} {W : Profile N.q}
variable {X X' : Type} [Reps X X'] {S : Tile X} {c : X → Pair}
variable {a b : X → K → K} (G : Twirl W S a b) (B : Bright W S c)
variable {i : X} (hi : i ∈ S.dom)
include G B hi
local notation "d" => (turnOver (c i) (a i) (b i))
local notation "f" => (tickOver (a i))
local notation "ψ" => (b i)

theorem pitch (t) :
    (dialL d.2 t)⁻¹ * incline (a i) t = (dialL (c i).2 (f t))⁻¹ ∧
    (dialL d.2 t)⁻¹ * speed ψ t + slipRate d.2 t = slipRate (c i).2 (f t) := by
  have r := (G.unit hi t).ne_zero
  have l := ((B.beat hi).exactL (f t)).ne_zero
  let L := dialL (c i).2 (f t)
  let V := dialV (c i).2 (f t)
  let z := incline (a i) t
  change (z*L)⁻¹*z = L⁻¹ ∧
    (z*L)⁻¹ * speed ψ t + -(z*V+speed ψ t)/(z*L) = -V/L
  change z ≠ 0 at r
  change L ≠ 0 at l
  constructor
  · field_simp
  · field_simp; ring

theorem shift_hd (t φ) :
    HasDifZ (fun y => (f y.1, ψ y.1+y.2)) (t, φ) (Tram.tempo d.2 t) (Tram.tempo (c i).2 (f t)) := by
  have j := HasDifZ.id (x := (t, φ)) (v := ((dialL d.2 t)⁻¹, slipRate d.2 t))
  have h := (G.shift.at_i hi).atZ t
  have k := (j.fst.comp (G.ht hi t)).pair ((j.fst.comp h).add j.snd)
  rw [(G.ht hi t).difZ_eq_smul, (G.d hi t).difZ, h.difZ_eq_smul, smul_eq_mul, smul_eq_mul] at k
  change HasDifZ _ _ _
    ((dialL (c i).2 (f t))⁻¹, slipRate (c i).2 (f t))
  rw [← (G.pitch B hi t).1, ← (G.pitch B hi t).2]
  exact k

variable [KmanTheory] [SS.ToolsTheory] [KShellTheory]
  [IntegrationTheory] [GenericTheory] [ElemTheory]

omit B in
theorem raw (t n j) :
    readout N.q.width d.1 t j n =
    drag (moveM false (ψ t) * kick (incline (a i) t) (speed ψ t) (face t n))
      (readout N.q.width (c i).1 (f t) j (move false (ψ t) n)) := by
  let z := frameAt false f ψ t
  have k : z.jac (face t n) =
      moveM false (ψ t) * kick (incline (a i) t) (speed ψ t) (face t n) := by
    rw [z.jac_eq (by rfl), ← (G.d hi t).difZ]
    rfl
  rw [← k]
  refine readout_pull (g := d.1) (g' := (c i).1) z n (fun r _ => ?_) j
  change gpull (swing false f ψ) (c i).1 (ktx t _) = _
  rw [gpull, jac_swing, swing_ray, ktx_zero]
  · rfl
  · exact G.ht hi t
  · exact (G.shift.at_i hi).atZ t

variable [KBridgeTheory]

theorem tap {τ} (h : GoodTest τ) (j t φ) :
    senseTap N.q.width d.2 d.1 τ j t φ =
    senseTap N.q.width (c i).2 (c i).1 τ j (f t) (ψ t+φ) := by
  let A := decal (dialL (c i).2 (f t))⁻¹ (slipRate (c i).2 (f t)) (ψ t+φ) τ
  let D := readout N.q.width (c i).1 (f t) j
  have hA : sky.Cell 0 A :=
    cell_decal h (Val.frozen .id)
      (.const ((B.Li.at_i hi).price (x := f t) trivial))
      (.const ((B.ratio.at_i hi).price (x := f t) trivial))
      (.const (price_rotM (ψ t+φ)))
  have hD : sky.Cell _ D :=
    (B.bulk.raw j).at_i (i := (i, f t)) ⟨hi, trivial⟩
  have e := kArea_move false (ψ t) ((hA.eePair hD).lifts.mono
    (show univ ⊆ kArea2.set by rw [kArea_set]))
  refine Eq.trans (integralZ_congr' (fun n _ => ?_)) e
  rw [G.raw hi, pair_drag, ← both, threadDecal,
    (G.pitch B hi t).1, (G.pitch B hi t).2]

theorem tap_iter {τ} (h : GoodTest τ) (j n t φ) :
    (sift d.2)^[n] (senseTap N.q.width d.2 d.1 τ j) t φ =
    (sift (c i).2)^[n] (senseTap N.q.width (c i).2 (c i).1 τ j) (f t) (ψ t+φ) := by
  induction n generalizing t φ with
  | zero => exact G.tap B hi h j t φ
  | succ n ih =>
    have k := ((B.tap_cell B.bulk h j).sift_iter B n).holAt hi (f t) (ψ t+φ)
    let T := G.bright B
    have l := ((T.tap_cell T.bulk h j).sift_iter T n).holAt hi t φ
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply' (sift (c i).2),
      sift_eq _ l, sift_eq _ k]
    exact (((G.shift_hd B hi t φ).comp k).congr (.of_forall fun _ => (ih _ _).symm)).difZ

theorem dec (r : N.reader.Ok) (t φ) :
    decoded N d t φ = decoded N (c i) (f t) (ψ t+φ) := by
  apply congrArg N.reader.decode
  funext m j l
  exact G.tap_iter B hi (r.test l) j m.val t φ

theorem image (r : N.reader.Ok) (t) :
    imageField N d t =
      Spectrum.observe (turntable (ψ t)) (imageField N (c i) (f t)) := by
  let A := fun φ => Spectrum.observe (turntable (-φ)) (decoded N (c i) (f t) φ)
  have g : spinner.Val A :=
    ((B.portrait r).at_i (i := (i, f t)) ⟨hi, trivial⟩).toVal
  rw [imageField, imageField]
  apply observe_average (φ := ψ t) g
  intro φ
  dsimp only [A]
  rw [G.dec B hi r, ← Spectrum.observe_mul, ← turn_add, neg_add_rev, neg_add_cancel_right]

variable (L : Permit N M)
include L

theorem catches (x k t) :
    received N M d x k t =
    received N M (c i) (x + offset M (c i).2 (a i) ψ) k (f t) := by
  have st s φ : M.step (x + unstep M s φ) 0 = M.step x 0 + s := by
    change M.radius * (x 0 + _⁻¹ * s) = _
    rw [mul_add, mul_inv_cancel_left₀ L.time_pos.ne']
    rfl
  have sp s φ : M.step (x + unstep M s φ) 1 = M.step x 1 + φ := by
    change M.ang * (x 1 + _⁻¹ * φ) = _
    rw [mul_add, mul_inv_cancel_left₀ L.ang_pos.ne']
    rfl
  rw [received, received, G.correct_time B hi, G.correct_ang B hi, G.image B hi L.reader,
    ← Spectrum.observe_mul, ← turn_add, offset, st, sp, add_right_comm (clock ..),
    add_assoc (clock ..)]
  have e (p v q w : K) : p + (-(v+p+q) - w) = -v - (w+q) := by abel
  rw [e]

/-- Exact local gauge invariance up to the two offsets. -/
theorem covariance {x k v} (hx : S.Cell 0 x) (hk : Music M W S v k) :
    ribbon N M d (x i) (k i) =
    ribbon N M (c i) (x i + offset M (c i).2 (a i) ψ) (k i) := by
  have h := L.receiver B (hx.add (G.offset_cell B L)) hk
  simp only [ribbon, G.pace B hi, G.catches B hi L, mul_assoc]
  exact congrArg (ftn * ·) (G.cov hi ((B.pace.mul h).at_i hi).toVal)

end Twirl
end

/-! ## Infinitesimal version -/

section

open ZoomCalc Kin Kin.Rock AxK Kiosk Tile Set Ext Kin.Slab StageFloor Filter
open Tram hiding tempo
open scoped Matrix

variable [Request] [Design] [Block]

/-- A bulk metric in Gaussian form through the cabin lane. -/
def Blank (w : ℝ) (g : Inn) : Prop :=
  ∀ x ∈ cabin, srad x ∈ lane w → g x *ᵥ dr x = (3:K) • dr x

/-- Tangent to Gaussian metrics. -/
def Clean (w : ℝ) (h : Inn) : Prop :=
  ∀ x ∈ cabin, srad x ∈ lane w → h x *ᵥ dr x = 0

section
open Matrix

variable {w : ℝ} {f g : Inn}

theorem Clean.sub (h : Clean w f) (k : Clean w g) : Clean w (f-g) :=
  fun _ hx hr => by rw [Pi.sub_apply, sub_mulVec, h _ hx hr, k _ hx hr, sub_self]

theorem Clean.smul (h : Clean w f) (s : K) : Clean w (s • f) :=
  fun _ hx hr => by rw [Pi.smul_apply, smul_mulVec, h _ hx hr, smul_zero]

theorem blank_variation [ArcTheory] {c : K → Pair} (p : PathPair c)
    (h : ∀ z ∈ delta, Blank w (c z).1) :
    Clean w (vary c).1 := by
  intro x hx hr
  have e := ((p.bulk x hx).hasDifZ zero_mem_delta 1).mulVecZ (.const (dr x))
  rw [mulVec_zero, add_zero] at e
  exact e.uniq ((HasDifZ.const ((3:K) • dr x)).congr
    (eventually_of_mem delta_near fun _ hz => (h _ hz _ hx hr).symm))

theorem blank_turn [ArcTheory] [AxK.Theory] {a b} (ha : ∀ t, HolAt a t) (hb : ∀ t, HolAt b t)
    {c : Pair} (h : Blank w c.1) : Blank w (turnOver c a b).1 := by
  intro x hx hr
  let y := swirl a b x
  let R := moveM false (b (x 0))
  let J := Cal.Jac (swirl a b) x
  have e : J = R * kick (speed (tickOver a) (x 0)) (speed b (x 0)) x := by
    rw [show J = _ from jac_swing false (HolAt.id.add (ha (x 0))) (hb (x 0)),
      Screw.jac_eq _ rfl]
    rfl
  have d : dr y = R *ᵥ dr x := dr_swing ..
  have jd : J *ᵥ dr x = dr y := by rw [e, d, ← mulVec_mulVec, kick_dr]
  have jt : Jᵀ *ᵥ dr y = dr x := by
    rw [d, e, transpose_mul, mulVec_mulVec, Matrix.mul_assoc,
      show Rᵀ * R = 1 from moveM_orth .., Matrix.mul_one, kick_dr']
  have eq : srad y = srad x := srad_swing ..
  have g := h y (by change srad y ∈ Icc 3 4; rwa [eq]) (by rwa [eq])
  change (Jᵀ * c.1 y * J) *ᵥ _ = _
  rw [← mulVec_mulVec, jd, ← mulVec_mulVec, g, mulVec_smul, jt]

end

def debt (M : Marks) (d : Dials) (α β : K → K) :=
  unstep M (-ave (fun t => α t * (ftn * tempo d t)))
    (-ave (fun t => α t * bias d t + β t))

def held (d : Dials) (α β : K → K) (t : K) :=
  (α t * dialL d t, α t * dialV d t + β t)

abbrev chord (α : K → K) (z : K) : K → K := z • α

def shiftBy (M : Marks) (d : Dials) (α β : K → K) (z : K) :=
  offset M d (chord α z) (chord β z)

def swingBy (α β : K → K) (z : K) :=
  swirl (chord α z) (chord β z)

def sweep (c : Pair) (α β : K → K) (z : K) :=
  turnOver c (chord α z) (chord β z)

variable {α β : K → K}

section

theorem chord_zero : chord α 0 = 0 := zero_smul ..

theorem shiftBy_zero (M d α β) : shiftBy M d α β 0 = 0 := by
  rw [shiftBy, chord_zero, chord_zero, offset_zero]

theorem tick_zero (t) : tickOver (chord α 0) t = t := by
  rw [tickOver, chord_zero, Pi.zero_apply, add_zero]

theorem chord_hd (α t) :
    HasDifZ (fun z => chord α z t) 0 1 (α t) := by
  simpa only [one_mul, mul_zero, add_zero] using!
    (HasDifZ.id (x := (0:K)) (v := 1)).mul (.const (α t))

theorem tick_hd (α t) :
    HasDifZ (fun z => tickOver (chord α z) t) 0 1 (α t) := by
  simpa only [zero_add] using! (HasDifZ.const t).add (chord_hd α t)

variable [ArcTheory]

variable {t : K}

theorem advect_hd (α) {f : K → K} (h : HolAt f t) {δ} (hf : HasDifZ f t 1 δ) :
    HasDifZ (fun z => f (tickOver (chord α z) t)) 0 1 (α t * δ) := by
  have g : HolAt f (tickOver (chord α 0) t) := by rwa [tick_zero]
  have e := (tick_hd α t).comp g
  rwa [tick_zero, h.difZ_eq_smul, hf.difZ] at e

theorem chord_speed (ha : HolAt α t) (z) :
    speed (chord α z) t = z * speed α t :=
  ((ha.hasDifZ 1).const_smul z).difZ

theorem chord_speed_hd (ha : HolAt α t) :
    HasDifZ (fun z => speed (chord α z) t) 0 1 (speed α t) := by
  simp only [chord_speed ha]
  exact chord_hd (fun t => speed α t) t

theorem rate_hd (ha : HolAt α t) {f : K → K} (h : HolAt f t) :
    HasDifZ (fun z => incline (chord α z) t * f (tickOver (chord α z) t))
      0 1 (speed (fun t => α t * f t) t) := by
  have g := ((HasDifZ.const 1).add (chord_speed_hd ha)).mul (advect_hd α h (h.hasDifZ 1))
  rw [zero_add, tick_zero, chord_speed ha, zero_mul, add_zero, one_mul] at g
  rw [speed, ((ha.hasDifZ 1).mul (h.hasDifZ 1)).difZ]
  exact g

theorem sweep_row {c : Pair} (hl : HolAt (dialL c.2) t) (hv : HolAt (dialV c.2) t)
    (ha : HolAt α t) (hb : HolAt β t) :
    HasDifZ (fun z => ((sweep c α β z).2 t).2) 0 1 (difZ (held c.2 α β) t 1) := by
  unfold held
  rw [(((ha.mul hl).hasDifZ 1).pair (((ha.mul hv).hasDifZ 1).add (hb.hasDifZ 1))).difZ]
  exact (rate_hd ha hl).pair ((rate_hd ha hv).add (chord_speed_hd hb))

variable [AxK.Theory]

theorem sweep_zero (c α β) : sweep c α β 0 = c := by
  rw [sweep, chord_zero, chord_zero, turn_zero]

theorem swingBy_hd (α β x) :
    HasDifZ (fun z => swingBy α β z x) 0 1 (swingField α β x) := by
  have b := (chord_hd β (x 0)).comp (holAt_moveM false _)
  have h := (b.mulVecZ (.const x)).add ((chord_hd α (x 0)).smul (.const dt))
  rw [difZ_moveM_dir, chord_zero, Pi.zero_apply, moveM_zero, Matrix.one_mulVec,
    Matrix.one_mulVec, add_zero, smul_zero, add_zero] at h
  simp only [swingBy, swirl_add]
  rw [swingField, add_comm]
  exact h

theorem sweep_bulk {c : Pair} {x} (hg : HolAt c.1 x)
    (ha : HolAt α (x 0)) (hb : HolAt β (x 0)) :
    HasDifZ (fun z => (sweep c α β z).1 x) 0 1 (EE.Spot.lieCov (swingField α β) c.1 x) := by
  refine pull_variation (φ := swingBy α β) ?_ (.of_forall (swingBy_hd α β))
    (by rw [swingBy, chord_zero, chord_zero, swirl_zero]) hg
  unfold Function.uncurry
  simp only [swingBy, swirl_add]
  have i := HolAt.id (x := ((0:K), x))
  have t := i.snd.apply 0
  have r := (i.fst.mul (t.thenAtR hb)).thenAtR (holAt_moveM false _)
  have e := (r.mulVecZ i.snd).add ((i.fst.mul (t.thenAtR ha)).smul (.const dt))
  exact e
end

theorem scaled {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
    {f : K → A} {v} (h : HasDifZ f 0 1 v) (s : K) :
    HasDifZ (fun z => f (s*z)) 0 1 (s • v) := by
  simpa only [smul_eq_mul, mul_one, zero_add, mul_comm _ s] using
    hasDifZ_line_iff.mpr (h.dir_smul s)

variable {p : Pilot} {W : Profile p} {s : K} {u v : ℝ}

theorem ave_move [IntegrationTheory] {f : K → K → K} {δ} (hs : s ≠ 0)
    (h : (W.desk slot).Cell v (fun z => f (s*z.1) z.2))
    (hd : ∀ t, HasDifZ (fun z => f z t) 0 1 (δ t)) :
    HasDifZ (fun z => ave (f z)) 0 1 (ave δ) := by
  have g (t) : Shoots (fun z => f (s*z) t) (s * δ t) :=
    ⟨(h.at_t t).arc (p := fun z => z) ⟨.id, fun _ hz => hz⟩, scaled (hd t) s⟩
  have k := (Shoots.integral (μ := boxZ 0 cycle) (f := fun z => f (s*z)) (fun t _ => g t)
    (fun _ hz => (h.at_i hz).lifts.mono (subset_univ _))).dif
  have j := unscale (a := fun z => integralZ (boxZ 0 cycle) (f z)) hs k
  rw [integralZ_const_mul, smul_eq_mul, inv_mul_cancel_left₀ hs] at j
  exact j.const_smul _

abbrev Tiny (W : Profile p) (s : K) (α β : K → K) : Prop :=
  Twirl W slot (fun z => chord α (s*z)) (fun z => chord β (s*z))

theorem tiny (ha : W.hour.Cell u α) (hb : W.hour.Cell u β) :
    Tiny W (mon (life-u)) α β :=
  let e : (W.desk slot).Cell ((life-u)+0) (fun z => mon (life-u)*z.1) :=
    (Cell.const (Price.mon _)).mul (Cell.slot_id.comp .fst)
  ⟨(e.mul (ha.comp .snd)).mono (by price []), (e.mul (hb.comp .snd)).mono (by price [])⟩

variable [ArcTheory] [IntegrationTheory] [GenericTheory] [AxK.Theory]

theorem shiftBy_hd {c} (B : Bright W slot (fun _ => c))
    (hs : s ≠ 0) (G : Tiny W s α β) (M) :
    HasDifZ (shiftBy M c.2 α β) 0 1 (debt M c.2 α β) := by
  have t : HasDifZ (fun z => setTime c.2 (chord α z)) 0 1
      (-ave (fun r => α r * (ftn * tempo c.2 r))) := by
    have m := (B.offset.comp G.map).add
      (((Cell.const (Price.mon life)).mul G.more).mono (by price []))
    refine HasDifZ.neg (ave_move (f := fun z r =>
      late c.2 (tickOver (chord α z) r) + ftn * chord α z r) hs m (fun r => ?_))
    have j := advect_hd α ((B.offset.at_i zero_mem_delta).atZ r) (B.late_hd zero_mem_delta r)
    rw [show α r * (ftn * tempo c.2 r) =
      α r * (ftn * (tempo c.2 r-1)) + ftn * α r by ring]
    exact j.add ((chord_hd α r).const_smul _)
  have h : HasDifZ (fun z => setAngle c.2 (chord α z) (chord β z)) 0 1
      (-ave (fun r => α r * bias c.2 r + β r)) := by
    have m := (B.turn.comp G.map).add (G.shift.mono (by price []))
    refine HasDifZ.neg (ave_move (f := fun z r =>
      angle c.2 (tickOver (chord α z) r) + chord β z r) hs m (fun r => ?_))
    exact (advect_hd α ((B.turn.at_i zero_mem_delta).atZ r) (B.turn_hd zero_mem_delta r)).add
      (chord_hd β r)
  apply hasDifZ_pi_iff.mpr
  intro i
  fin_cases i
  · exact t.const_smul M.radius⁻¹
  · exact h.const_smul M.ang⁻¹

end

section

open ZoomCalc Kin Kin.Rock AxK Kiosk Tile Set Ext Kin.Slab StageFloor Filter
open Tram hiding tempo
open scoped Matrix

variable [Request] [Design] [Block]

variable {N : Panel} {M : Marks} {W : Profile N.q} {u v : ℝ}
variable [ArcTheory] [AxK.Theory] [IntegrationTheory] [GenericTheory] [ElemTheory]
variable [KmanTheory] [KBridgeTheory] [KShellTheory] [SS.ToolsTheory]

/-- Infinitesimal covariance on flat reads. `held` is what gets differentiated
in the transformation law for the two kinematical knobs. -/
theorem Permit.swings {X X' : Type} [Reps X X'] {S : Tile X} {c : X → Pair} {x k}
    (L : Permit N M) (B : Bright W S c) (hx : S.Cell 0 x) (hk : Music M W S v k)
    {i} (hi : i ∈ S.dom) (blank : Blank N.q.width (c i).1)
    {α β} (ha : W.hour.Cell u α) (hb : W.hour.Cell u β) :
    ∃ h : Pair, Lit W h ∧ Clean N.q.width h.1 ∧
      EqOn h.1 (EE.Spot.lieCov (swingField α β) (c i).1) cabin ∧
      (∀ t, (h.2 t).2 = difZ (held (c i).2 α β) t 1) ∧
      stateRead N M (c i) (x i) (k i) h =
        offsetRead N M (c i) (x i) (k i) (debt M (c i).2 α β) := by
  let s := mon (life-u)
  have hs : Low (life-u) s := by unfold s; zprice []
  have G : Tiny W s α β := tiny ha hb
  have e : slot.Map S (fun _ => i) := .const hi
  let R z := sweep (c i) α β (s*z)
  have j : Bright W slot R := G.bright (B.reindex e)
  have rz : R 0 = c i := by unfold R; rw [mul_zero, sweep_zero]
  have h := j.toFilm.diff
  have r := j.path.runs
  refine ⟨s⁻¹ • vary R, (h.smul (.const hs.inv)).plays.lit zero_mem_delta, ?_, ?_, ?_, ?_⟩
  · exact (blank_variation j.path (fun z hz => blank_turn
      (G.more.at_i hz).atZ (G.shift.at_i hz).atZ blank)).smul _
  · intro y hy
    have k := unscale (a := fun z => (sweep (c i) α β z).1 y) hs.ne_zero
      (r.bulk hy).dif
    exact k.uniq (sweep_bulk ⟨_, (W.hall S).hol B.bulk.toVal (Profile.close hi hy)⟩
      (ha.atZ _) (hb.atZ _))
  · intro t
    have k := unscale (a := fun z => ((sweep (c i) α β z).2 t).2) hs.ne_zero
      (r.screen (t, KSph.toSph 0)).dif.snd
    exact k.uniq (sweep_row ((B.L.at_i hi).atZ t) ((B.V.at_i hi).atZ t) (ha.atZ _) (hb.atZ _))
  · have l := (L.explore j (hx.comp e) (hk.reindex e) zero_mem_delta).path j.toFilm
    rw [rz] at l
    have q (z) (hz : z ∈ delta) := G.covariance (B.reindex e) hz L (hx.comp e) (hk.reindex e)
    have k' := unscale (a := fun z =>
      ribbon N M (c i) (x i + shiftBy M (c i).2 α β z) (k i)) hs.ne_zero
      (l.congr (eventually_of_mem delta_near q))
    have hol : HolAt (fun y => ribbon N M (c i) y (k i)) (x i + shiftBy M (c i).2 α β 0) := by
      rw [shiftBy_zero, add_zero]; exact L.offset_at B hx hk hi
    have g := ((HasDifZ.const (x i)).add (shiftBy_hd (B.reindex e) hs.ne_zero G M)).comp hol
    rw [shiftBy_zero, add_zero, zero_add] at g
    exact ((L.explore B hx hk hi).smul (h.plays.lit zero_mem_delta) _).trans (k'.uniq g)

end

/-! ## The two moments -/

open ZoomCalc Kin Kin.Rock AxK Kiosk Tile Set Ext Kin.Slab StageFloor Filter
open Tram hiding tempo
open scoped Matrix

variable [Request] [Design] [Block]

abbrev Row := K × K

def grip (d : Dials) (r : Row) (t : K) : Row :=
  (r.1 * (dialL d t)⁻¹, r.2 - r.1 * (dialL d t)⁻¹ * dialV d t)

def baton (d : Dials) (r : Row) :=
  swingField (fun t => (grip d r t).1) (fun t => (grip d r t).2)

/-- Bulk defect pairing. -/
def tax (D X : Patch) :=
  slab cycle (fun x => D x ⬝ᵥ X x)

def owed (D : Patch) (d : Dials) : Row :=
  (tax D (baton d (1, 0)), tax D (baton d (0, 1)))

/-- Amount to demand as offset derivative given two stabilizer moments. -/
def demand (M : Marks) (d : Dials) (q : Row) : KV 2 :=
  ![-M.radius * ftn⁻¹ * (ave (dialL d) * q.1 + ave (dialV d) * q.2),
    -M.ang * q.2]

theorem tax_zero (X) : tax 0 X = 0 := by
  simp only [tax, Pi.zero_apply, zero_dotProduct, slab_zero]

theorem demand_zero (M d) : demand M d 0 = 0 := by
  ext i; fin_cases i <;> simp [demand]

theorem held_grip {d} (h : Beat d) (r : K → Row) (t) :
    held d (fun t => (grip d (r t) t).1) (fun t => (grip d (r t) t).2) t = r t := by
  simp only [grip, held, add_sub_cancel, inv_mul_cancel_right₀ (h.exactL t).ne_zero]

theorem grip_held {d} (h : Beat d) (α β) (t) :
    grip d (held d α β t) t = (α t, β t) := by
  simp only [grip, held, mul_inv_cancel_right₀ (h.exactL t).ne_zero, add_sub_cancel_left]

theorem baton_parts (d r x) :
    baton d r x = r.1 • baton d (1, 0) x + r.2 • baton d (0, 1) x := by
  simp only [baton, swingField, grip]
  module

theorem tax_owed (D d r) :
    tax D (baton d r) = r.1 * (owed D d).1 + r.2 * (owed D d).2 := by
  simp_rw [tax, baton_parts d r, dotProduct_add, dotProduct_smul, smul_eq_mul]
  rw [slab_add, slab_mul, slab_mul]
  rfl

variable {p : Pilot} {W : Profile p}
variable {X X' : Type} [Reps X X'] {S : Tile X} {c : X → Pair} {u v : ℝ}
variable {N : Panel} {M : Marks}

theorem debt_held {d α β r} (h : ∀ t, held d α β t = r) :
    debt M d α β = unstep M (-(ftn * (r.1 / ave (dialL d))))
      (-(r.2 - ave (dialV d) * (r.1 / ave (dialL d)))) := by
  have l t : α t * (ftn * tempo d t) = ftn * (r.1 / ave (dialL d)) := by
    rw [← h t, held, tempo]
    dsimp only
    ring
  have m t : α t * bias d t + β t = r.2 - ave (dialV d) * (r.1 / ave (dialL d)) := by
    change α t * (dialV d t - _ * (dialL d t / _)) + _ = _
    rw [← h t, held]
    dsimp only
    ring
  simp only [debt, l, m, ave_const]

theorem cash_debt (L : Permit N M) {d α β r} (l : ave (dialL d) ≠ 0)
    (h : ∀ t, held d α β t = r) (q) :
    demand M d q ⬝ᵥ debt M d α β = r.1 * q.1 + r.2 * q.2 := by
  have := L.time_pos.ne'
  have := L.ang_pos.ne'
  have e : ftn ≠ 0 := (mon_pos _).ne'
  rw [debt_held h]
  simp [demand, unstep, dotProduct, Fin.sum_univ_two]
  field_simp
  ring

variable [AxK.Theory]

theorem swing_field [KmanTheory] {α β : X → K → K}
    (a : (W.desk S).Cell u (fun z => α z.1 z.2))
    (b : (W.desk S).Cell u (fun z => β z.1 z.2)) :
    Field W S u (fun i => swingField (α i) (β i)) :=
  (((a.comp (W.hall S).clock).smul (.const price_dt)).add
    ((b.comp (W.hall S).clock).smul (W.hall S).axial)).mono (by price [])

namespace Bright

variable [ArcTheory] (B : Bright W S c)
include B

theorem grip_cell {r} (h : (W.desk S).Cell u r) :
    (W.desk S).Cell u (fun z => grip (c z.1).2 (r z) z.2) :=
  ((h.fst.mul B.Li).mono (by price [])).pair
    (h.snd.sub (((h.fst.mul B.Li).mul B.V).mono (by price [])))

variable [IntegrationTheory] [GenericTheory]

omit [ArcTheory] in
theorem demand_cell (L : Permit N M) {q} (h : S.Cell u q) :
    S.Cell (u-life) (fun i => demand M (c i).2 (q i)) := by
  apply Cell.pi
  intro j
  fin_cases j
  · have t : Price (-life) (-M.radius * ftn⁻¹) := by zprice [L.time_small]
    exact ((Cell.const t).mul ((B.L.ave.mul h.fst).add
      ((B.V.ave.mul h.snd).mono (by price [])))).mono (by price [])
  · exact ((Cell.const L.ang_small.neg).mul h.snd).mono (by price [])

variable [KmanTheory]

omit [IntegrationTheory] [GenericTheory] in
theorem baton_field {r} (h : S.Cell u r) :
    Field W S u (fun i => baton (c i).2 (r i)) :=
  let g := B.grip_cell (h.comp .fst)
  swing_field g.fst g.snd

variable [KBridgeTheory]

theorem owed_cell {D} (h : Field W S u D) :
    S.Cell (u-life) (fun i => owed (D i) (c i).2) := by
  have g r (hr : Price 0 r) :
      S.Cell (u-life) (fun i => tax (D i) (baton (c i).2 r)) :=
    (Field.deposit (h.dot (B.baton_field (.const hr)))).mono (by price [])
  exact (g (1, 0) (Price.one.pair .zero)).pair (g (0, 1) (Price.zero.pair .one))

end Bright

/-- Bulk work. -/
def spend (F h : Inn) :=
  slab cycle (fun x => EE.pair (F x) (h x))

omit [AxK.Theory] in
theorem spend_congr {g h : Inn} (e : EqOn g h cabin) (F) :
    spend F g = spend F h :=
  slab_congr _ (fun _ hx => congrArg _ (e hx))

/-- The obstruction compatibility condition for radial completion. -/
def Resolved (w : ℝ) (c : Pair) (D : Patch) (f : Inn) : Prop :=
  ∀ r, Clean w (EE.Spot.lieCov (baton c.2 r) c.1) ∧
    spend f (EE.Spot.lieCov (baton c.2 r) c.1) = tax D (baton c.2 r)

namespace Permit

variable [ArcTheory] [IntegrationTheory] [GenericTheory] [ElemTheory]
variable [KmanTheory] [KBridgeTheory] [KShellTheory] [SS.ToolsTheory]
variable {μ : Profile N.q} {x : X → KV 2} {k : X → Signal} {i : X}
variable (L : Permit N M) (B : Bright μ S c) (hx : S.Cell 0 x)
  (hk : Music M μ S v k) (hi : i ∈ S.dom)
include L B hx hk hi

theorem pay_flat {h} (hl : Lit μ h) (hf : Flat h) :
    spend (stamp N M (c i) (x i) (k i)) h.1 = stateRead N M (c i) (x i) (k i) h :=
  let ⟨_, g⟩ := hl.bulk.cost
  L.refund B hx hk (h := fun _ => h) (hl.bulk.film g) hi hf

theorem resolved (blank : Blank N.q.width (c i).1) {D} (h : ∀ y,
    offsetRead N M (c i) (x i) (k i) y =
      demand M (c i).2 (owed D (c i).2) ⬝ᵥ y) :
    Resolved N.q.width (c i) D (stamp N M (c i) (x i) (k i)) := by
  intro r
  obtain ⟨_, hr⟩ := exists_price r
  have g := (B.grip_cell (.const hr)).at_i hi
  have e := held_grip (B.beat hi) (fun _ => r)
  obtain ⟨d, dl, cl, eq, row, val⟩ := L.swings B hx hk hi blank g.fst g.snd
  change EqOn _ (EE.Spot.lieCov (baton (c i).2 r) _) _ at eq
  rw [funext e] at row
  have df : Flat d := fun t => by rw [row, difZ_const]
  refine ⟨fun x hx hr => eq hx ▸ cl x hx hr, ?_⟩
  rw [← spend_congr eq, L.pay_flat B hx hk hi dl df, val, h, tax_owed]
  exact cash_debt L (B.exact_av hi).ne_zero e _

end Permit

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Paneling
