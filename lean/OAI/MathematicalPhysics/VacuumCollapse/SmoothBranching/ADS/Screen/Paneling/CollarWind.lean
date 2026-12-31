module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Paneling.CollarDamping
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.EE.More

/-!
# Transport on a screen chute

We carry the completion and target gauge work between the original
collar and the chute collar (where the metric is Gaussian in the
radial lane). This includes first variations when varying the chute
itself.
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
open Matrix

variable [Request] [Design] [Block]

/-! ## Lie derivatives of a pullback -/

def strain (g : Inn) (φ V : Patch) : Inn := fun x =>
  let J := Cal.Jac φ x
  let A := Cal.Jac V x
  Jᵀ * difZ g (φ x) (V x) * J + Aᵀ * g (φ x) * J + Jᵀ * g (φ x) * A

section

variable [ArcTheory]
variable {φ V : Patch} {x : KV 4} {g : Inn}

theorem strain_lie (h : HolAt φ x) (j : HolAt (Cal.Jac φ) x)
    (k : HolAt g (φ x)) (v : HolAt V x)
    {Y : Patch} (y : HolAt Y x)
    (e : (fun z => Cal.Jac φ z *ᵥ Y z) =ᶠ[nhdsZ x] V) :
    strain g φ V x = EE.Spot.lieCov Y (gpull φ g) x := by
  have jac : Cal.Jac V x = difZ (Cal.Jac φ) x (Y x) + Cal.Jac φ x * Cal.Jac Y x := by
    apply v.Jac_eqR
    intro w
    rw [add_mulVec, d2_comm h j, ← mulVec_mulVec]
    exact ((j.hasDifZ w).mulVecZ (y.hasDifZ_JacR w)).congr e
  have t : HolAt (gpull φ g) x :=
    (j.transposeZ.matMulZ (h.thenAtR k)).matMulZ j
  rw [lie t]
  have z := j.hasDifZ (Y x)
  unfold gpull
  rw [strain, ((z.transposeZ.matMulZ ((h.hasDifZ_JacR (Y x)).comp k)).matMulZ z).difZ,
    ← mem_of_mem_nhdsZ e, jac]
  simp only [transpose_add, transpose_mul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
  abel

theorem lie_pull (h : HolAt φ x) (j : HolAt (Cal.Jac φ) x)
    (k : HolAt g (φ x)) {Y : Patch} (y : HolAt Y x)
    (v : HolAt V (φ x))
    (e : (fun z => Cal.Jac φ z *ᵥ Y z) =ᶠ[nhdsZ x] (fun z => V (φ z))) :
    gpull φ (EE.Spot.lieCov V g) x = EE.Spot.lieCov Y (gpull φ g) x := by
  have jac : Cal.Jac (fun z => V (φ z)) x = Cal.Jac V (φ x) * Cal.Jac φ x :=
    (h.thenAtR v).Jac_eqR fun w => by
      rw [← mulVec_mulVec, ← v.difZ_eq_JacR]
      exact (h.hasDifZ_JacR w).comp v
  rw [← strain_lie h j k (h.thenAtR v) y e, gpull, lie k]
  simp only [strain, jac, transpose_mul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]

end

theorem chart_variation [ArcTheory] {r : K} {x : KV 4} {φ : K → Patch} {g : K → Inn}
    (h : HolAt (Function.uncurry φ) (r, x))
    (k : HolAt (Function.uncurry g) (r, φ r x)) {V : Patch}
    (v : ∀ᶠ y in nhdsZ x, HasDifZ (fun t => φ t y) r 1 (V y)) :
    difZ (fun t => gpull (φ t) (g t) x) r 1 =
      gpull (φ r) (fun y => difZ (fun t => g t y) r 1) x + strain (g r) (φ r) V x := by
  have j := jac_variation h v
  have u : HasDifZ (fun t => φ t x) r 1 (V x) := mem_of_mem_nhdsZ v
  have a := (HasDifZ.id.pair u).comp k
  have b : difZ (Function.uncurry g) (r, φ r x) (1, 0) =
      difZ (fun t => g t (φ r x)) r 1 :=
    (((HasDifZ.id (x := r) (v := 1)).pair (.const (φ r x))).comp k).difZ.symm
  have c : difZ (Function.uncurry g) (r, φ r x) (0, V x) = difZ (g r) (φ r x) (V x) :=
    (((HasDifZ.const r).pair (HasDifZ.id (x := φ r x) (v := V x))).comp k).difZ.symm
  rw [show ((1:K), V x) = (1, 0)+(0, V x) by ext <;> simp,
    k.difZ_dir_add, b, c] at a
  change HasDifZ (fun t => g t (φ t x)) r 1 _ at a
  unfold gpull
  rw [((j.transposeZ.matMulZ a).matMulZ j).difZ, strain]
  simp only [Matrix.mul_add, Matrix.add_mul]
  abel

/-! ## Cabin change of variables -/

-- Background theories throughout these transport calculations.

set_option linter.unusedSectionVars false

variable {p : Pilot} {W : Profile p} {u v b : ℝ}
variable {X X' : Type} [Reps X X'] {S : Tile X} {i : X} {x : KV 4}
variable [ArcTheory] [AxK.Theory] [KmanTheory] [SS.ToolsTheory]

def Edge (x : KV 4) := srad x = 3 ∨ srad x = 4

theorem Edge.mem (h : Edge x) : x ∈ cabin := by
  change srad x ∈ Icc _ _
  rcases h with h | h <;> rw [h] <;> constructor <;> norm_num

structure Crossing (W : Profile p) (S : Tile X) (b : ℝ) (φ : X → Patch) : Prop
    extends Slip (W.hall S) b φ where
  fixed {i : X} {x : KV 4} : i ∈ S.dom → Edge x → φ i x = x

theorem Field.neatF {A A' : Type} [Reps A A'] [Prices A] [Arcs A]
    [AddCommGroup A] [Module K A] [Cart A]
    {f} (h : Field W S v (A := A) f) (hi : i ∈ S.dom) : NeatF cycle (f i) :=
  (h.plays.lit hi).wide.neat

namespace Crossing

variable {φ : X → Patch} (C : Crossing W S b φ)
include C

theorem backward : Crossing W S b (fun i => back p.width (φ i)) :=
  ⟨C.inverse, fun hi e => C.back_eq (Profile.close hi e.mem) (C.fixed hi e)⟩

theorem jacF : Field W S 0 (fun i => Cal.Jac (φ i)) := C.jac

theorem invF : Field W S 0 (fun i x => (Cal.Jac (φ i) x)⁻¹) :=
  C.jac.matrix_inv (fun _ ha => (C.det ha).low)

theorem detF : Field W S 0 (fun i x => (Cal.Jac (φ i) x).det) :=
  C.jac.det

theorem unit (hi : i ∈ S.dom) (hx : x ∈ cabin) : IsUnit (Cal.Jac (φ i) x).det :=
  (C.det (Profile.close hi hx)).ne_zero.isUnit

theorem cabin_map (hi : i ∈ S.dom) (hx : x ∈ cabin) : φ i x ∈ cabin :=
  let h := Profile.close (W := W) hi hx
  ⟨(C.sides h floor_three (C.fixed hi (.inl (radius_ride x (by norm_num))))).1.mpr hx.1,
    (C.sides h floor_four (C.fixed hi (.inr (radius_ride x (by norm_num))))).2.mpr hx.2⟩

theorem neat {A A' : Type} [Reps A A'] [Arcs A]
    (hi : i ∈ S.dom) {g : KV 4 → A} (k : NeatF cycle g) :
    NeatF cycle (fun x => g (φ i x)) where
  per x hx j hj := by
    have d : Field W S _ (fun i x => φ i x - x) := C.small
    have e := (d.neatF hi).per x hx j hj
    have m := k.per _ (C.cabin_map hi hx) j hj
    rw [shiftT_eq_add_smul] at m
    dsimp only
    rw [sub_eq_iff_eq_add.mp e, shiftT_eq_add_smul, ← add_assoc, sub_add_cancel]
    exact m
  smooth := by
    obtain ⟨w, k⟩ := k.smooth
    let r := max (W.hall S).w w
    have m : RegularZ r (φ i) cabin :=
      ((C.reg i).mono (fun _ hx => Profile.close hi hx)).weaken (le_max_left ..)
    refine ⟨r, k.comp m (fun _ hx => C.cabin_map hi hx) ?_⟩
    intro x hx y hy
    have d : High r (y-x) := hy
    have h := Profile.close (W := W) hi hx
    have e := C.gain ((W.hall S).mem_near h (d.mono (le_max_left ..))) h d.price
    have k := (e.high (lt_add_of_pos_right r C.pos)).add d
    rw [sub_sub_sub_comm, sub_add_cancel] at k
    exact k.mono (le_max_right ..)

/-- On either edge, the Jacobian fixes all tangents. -/
theorem tangent (hi : i ∈ S.dom) (hx : Edge x)
    {v} (hv : dr x ⬝ᵥ v = 0) : Cal.Jac (φ i) x *ᵥ v = v := by
  have d : HasDifZ (fun y => ride y (srad x)) x v v := by
    have f : HasDifZ (fun y => y + (srad x-srad y) • dr y) x v v := by
      simpa only [hv, sub_self, zero_smul, add_zero] using HasDifZ.id.add
        (((HasDifZ.const (srad x)).sub (r_hd hx.mem v)).smul (dr_hd hx.mem v))
    apply f.congr
    have m : disc 0 x ∈ nhdsZ x := ⟨0, subset_rfl⟩
    filter_upwards [m] with y hy
    have r := srad_high hy
    have k := ride_step (x := y) (by zprice +sign [r, hx.mem.1]) (srad x - srad y)
    rw [add_sub_cancel] at k
    exact k.symm
  have e : (fun y => φ i (ride y (srad x))) = fun y => ride y (srad x) :=
    funext fun y => C.fixed hi (by rw [Edge, radius_ride y (range_rx hx.mem).le]; exact hx)
  have h := C.hol (Profile.close hi hx.mem)
  have h' : HolAt (φ i) (ride x (srad x)) := by rwa [ride_self]
  have a := d.comp h'
  rw [e, ride_self, h.difZ_eq_JacR] at a
  exact a.uniq d

theorem normal (hi : i ∈ S.dom) (hx : Edge x) :
    (Cal.Jac (φ i) x)ᵀ *ᵥ dr x = (Cal.Jac (φ i) x).det • dr x := by
  have r : dr x = Rock.normal (pointer x) := dr_eq_normal (range_rx hx.mem).ne'
  have e : Cal.Jac (φ i) x * tang (pointer x) = 1 * tang (pointer x) := by
    rw [Matrix.one_mul]
    apply ext_of_mulVec_single
    intro j
    rw [← mulVec_mulVec]
    apply C.tangent hi hx
    rw [dotProduct_mulVec, ← mulVec_transpose, transpose_tang, r, tang_normal,
      zero_dotProduct]
  obtain ⟨k, t⟩ := normal_factor (m := pointer x) e (one_mulVec _)
    (by rw [transpose_one, one_mulVec])
  rw [k, det_one, mul_one, r]
  exact t

/-- Change of variables via divergence and the normal Piola rule. -/
theorem integral [GenericTheory] [IntegrationTheory] [KShellTheory] [KBridgeTheory]
    [WidthTheory] [Cal.ZoomTheory] (hi : i ∈ S.dom)
    {f} (k : NeatF cycle f) :
    slab cycle f = slab cycle (fun x => (Cal.Jac (φ i) x).det * f (φ i x)) := by
  obtain ⟨V, hv, e⟩ := div_onto k
  let J := Cal.Jac (φ i)
  let U x := (J x).det • ((J x)⁻¹ *ᵥ V (φ i x))
  have hu : NeatF cycle U :=
    (C.detF.neatF hi).smul ((C.invF.neatF hi).mulVec (C.neat hi hv))
  have u : EqOn (divAll U) (fun x => (Cal.Jac (φ i) x).det * f (φ i x)) cabin := by
    intro x hx
    dsimp only
    rw [← e (C.cabin_map hi hx)]
    have c : EE.Spot.IsChartAt (φ i) x :=
      ⟨fun j => (C.hol (Profile.close hi hx)).apply j, (C.unit hi hx).ne_zero⟩
    have l := c.div_pull (hv.niceV (C.cabin_map hi hx))
    simp only [EE.Spot.jac_self] at l
    exact l
  have n x (hx : Edge x) : dr x ⬝ᵥ U x = dr x ⬝ᵥ V x := by
    dsimp only [U, J]
    rw [C.fixed hi hx, dotProduct_smul, ← smul_dotProduct,
      ← C.normal hi hx, mulVec_transpose, ← dotProduct_mulVec, mulVec_mulVec,
      mul_nonsing_inv _ (C.unit hi hx.mem), one_mulVec]
  have ring (t r) (hr : r = 3 ∨ r = 4) : ringAvg (fun x => dr x ⬝ᵥ U x) t r =
      ringAvg (fun x => dr x ⬝ᵥ V x) t r := by
    unfold ringAvg
    congr 1
    funext a
    apply n
    rw [Edge, spoke_rad t (by rcases hr with rfl|rfl <;> norm_num)]
    exact hr
  rw [← slab_congr _ e, ← slab_congr _ u, divergence hv, divergence hu]
  simp only [fun t => ring t 3 (.inl rfl), fun t => ring t 4 (.inr rfl)]

end Crossing

/-! ## Push stress; pull force -/

def send (w : ℝ) (φ : Patch) (F : Pair) : Pair :=
  ((fun y =>
    let x := back w φ y
    let J := Cal.Jac φ x
    J.det⁻¹ • (J * F.1 x * Jᵀ)), F.2)

def receive (φ : Patch) (D : Patch) : Patch :=
  fun x =>
    let J := Cal.Jac φ x
    J.det • (Jᵀ *ᵥ D (φ x))

namespace Crossing

variable {φ : X → Patch} (C : Crossing W S b φ)
include C

theorem send_film {F} (h : Film W S v F) :
    Film W S v (fun i => send p.width (φ i) (F i)) where
  bulk := by
    have d := C.detF.inv (fun _ ha => (C.det ha).low)
    have a := ((d.smul ((C.jac.matMul h.bulk).matMul C.jac.transpose)).mono
      (show v ≤ -0+(0+v+0) by simp)).comp C.inverse.map
    exact a
  screen := h.screen
  sym hi := by
    intro x hx
    rw [Matrix.IsSymm]
    simp only [send, transpose_smul, transpose_mul, transpose_transpose,
      (h.sym hi _ (C.backward.cabin_map hi hx)).eq, Matrix.mul_assoc]

theorem receive_field {D} (h : Field W S v D) :
    Field W S v (fun i => receive (φ i) (D i)) :=
  (C.detF.smul (C.jac.transpose.mulVec (h.comp C.map))).mono (by simp)

variable (hi : i ∈ S.dom)
include hi

theorem past (hx : x ∈ cabin) {r r' : K}
    (le : r < r') (gap : Low p.width (r'-r)) (h : r' ≤ srad x) :
    r ≤ srad (φ i x) := by
  have k : High p.width (srad (φ i x) - srad x) :=
    srad_high (C.high (Profile.close hi hx))
  have : -(r'-r) < srad (φ i x) - srad x := by zprice +sign [k, sub_pos.mpr le, gap]
  linarith only [this, h]

theorem send_short {F : Pair} {r r'} (h : ShortF r F.1)
    (le : r < r') (gap : Low p.width (r'-r)) :
    ShortF r' (send p.width (φ i) F).1 := by
  intro x hx hk
  have a := h _ (C.backward.cabin_map hi hx) (C.backward.past hi hx le gap hk)
  simp only [send, a, Matrix.mul_zero, Matrix.zero_mul, smul_zero]

theorem receive_short {D} {r r'} (h : ShortF r D)
    (le : r < r') (gap : Low p.width (r'-r)) :
    ShortF r' (receive (φ i) D) := by
  intro x hx hk
  have a := h _ (C.cabin_map hi hx) (C.past hi hx le gap hk)
  simp only [receive, a, mulVec_zero, smul_zero]

variable [KShellTheory]
section

variable (e : EvenV (φ i))
include e

theorem jac_even (hx : x ∈ cabin) :
    Rev (Cal.Jac (φ i) x) (Cal.Jac (φ i) (parity x)) :=
  reflected_jac hx (C.hol (Profile.close hi hx)) (C.hol (Profile.close hi (reflected hx))) e

theorem back_even : EvenV (back p.width (φ i)) := by
  intro x hx
  have h := C.backward.cabin_map hi hx
  apply C.back_eq (Profile.close hi (reflected h))
  rw [e _ h]
  exact congrArg parity (C.apply_back (Profile.close hi hx))

theorem send_even {F : Pair} (h : EvenF F.1) :
    EvenF (send p.width (φ i) F).1 := by
  intro x hx
  have k := C.backward.cabin_map hi hx
  have j := C.jac_even hi e k
  unfold EvenAt
  simp only [send, C.back_even hi e _ hx, j.det]
  exact ((j.mul (h _ k)).mul j.transpose).smul _

theorem receive_even {D} (h : EvenV D) : EvenV (receive (φ i) D) := by
  intro x hx
  have j := C.jac_even hi e hx
  simp only [receive, e _ hx, j.det]
  exact (j.transpose.mv (h _ (C.cabin_map hi hx))).smul _

end

variable [GenericTheory] [IntegrationTheory] [KBridgeTheory] [WidthTheory] [Cal.ZoomTheory]

/-- The force-measure pull. -/
theorem toll {V Y D : Patch} (d : NeatF cycle D) (v : NeatF cycle V)
    (g : ∀ x ∈ cabin, Cal.Jac (φ i) x *ᵥ Y x = V (φ i x)) :
    tax (receive (φ i) D) Y = tax D V := by
  unfold tax
  rw [C.integral hi (d.dot v)]
  refine slab_congr _ fun x hx => ?_
  dsimp only [receive]
  rw [smul_dotProduct, mulVec_transpose, ← dotProduct_mulVec, g _ hx]; rfl

/-- Packet property needed for forcing: tests are slow fields. -/
theorem quiet {D} (d : NeatF cycle D)
    (g : ∀ V, LitF W V → tax D V = 0) (Y) (y : LitF W Y) :
    tax (receive (φ i) D) Y = 0 := by
  let V x := let z := back p.width (φ i) x; Cal.Jac (φ i) z *ᵥ Y z
  have l : LitF W V := by
    obtain ⟨w, yw⟩ := y.cost
    have k : Field W S (0+w) (fun j x =>
        let z := back p.width (φ j) x; Cal.Jac (φ j) z *ᵥ Y z) := by
      have a := (C.jac.mulVec (y.film yw)).comp C.inverse.map
      exact a
    exact k.plays.lit hi
  refine (C.toll hi d l.wide.neat ?_).trans (g _ l)
  intro x hx
  have eq : back p.width (φ i) (φ i x) = x := C.back_eq (Profile.close hi hx) rfl
  dsimp only [V]; rw [eq]

theorem bill {F} (f : Film W S v F)
    {a a' : Pair} (n : NeatF cycle a.1)
    (h : EqOn a'.1 (gpull (φ i) a.1) cabin)
    (k : a.2 = a'.2) :
    work cycle (send p.width (φ i) (F i)) a = work cycle (F i) a' := by
  rw [work, work, k]
  refine congrArg (· + _) ?_
  rw [C.integral hi (((C.send_film f).bulk.neatF hi).eePair n)]
  refine slab_congr _ (fun x hx => ?_)
  have eq : back p.width (φ i) (φ i x) = x := C.back_eq (Profile.close hi hx) rfl
  dsimp only [send]
  rw [h hx, gpull, eq, EE.pair_eq_trace, transpose_smul, smul_mul_assoc,
    trace_smul, smul_eq_mul, mul_inv_cancel_left₀ (C.unit hi hx).ne_zero, EE.pair_eq_trace,
    transpose_mul, transpose_transpose, transpose_mul,
    Matrix.mul_assoc, trace_mul_comm]
  simp only [Matrix.mul_assoc]

theorem tests {F} (f : Film W S v F)
    {a : Pair} (n : NeatF cycle a.1)
    {D} (d : NeatF cycle D)
    (t : Kin.Tests cycle (gpull (φ i) a.1, a.2) (F i) (receive (φ i) D)) :
    Kin.Tests cycle a (send p.width (φ i) (F i)) D := by
  intro V α β v
  let Y x := (Cal.Jac (φ i) x)⁻¹ *ᵥ V (φ i x)
  have y : Probe cycle Y α β := by
    refine ⟨(C.invF.neatF hi).mulVec (C.neat hi v.field), v.alpha, v.beta, ?_, ?_⟩
    · intro x hx
      dsimp only [Y]
      rw [C.fixed hi (.inr hx), v.outer _ hx, mulVec_zero]
    · intro T m
      let x := face T m
      have hx : Edge x := .inl (srad_face ..)
      have k := C.tangent hi hx (v := V x) (by
        unfold x
        rw [v.trace, dotProduct_add, dotProduct_smul, dotProduct_smul,
          dr_dot_axis, dotProduct_comm, dt_dotProduct, dr_zero, smul_zero, smul_zero, add_zero])
      change (Cal.Jac (φ i) x)⁻¹ *ᵥ V (φ i x) = _
      rw [C.fixed hi hx, ← k, mulVec_mulVec, nonsing_inv_mul _ (C.unit hi hx.mem), one_mulVec]
      exact v.trace T m
  have rel x (hx : x ∈ cabin) : Cal.Jac (φ i) x *ᵥ Y x = V (φ i x) := by
    dsimp only [Y]
    rw [mulVec_mulVec, mul_nonsing_inv _ (C.unit hi hx), one_mulVec]
  refine Eq.trans ?_ ((t _ _ _ y).trans (C.toll hi d v.field rel))
  refine C.bill hi f (n.lie v.field cycle_pos) ?_ rfl
  intro x hx
  symm
  have hx' := C.cabin_map hi hx
  have j := (C.jacF.neatF hi).holAt hx
  have h := C.hol (Profile.close hi hx)
  refine lie_pull h j (n.holAt hx') (y.field.holAt hx) (v.field.holAt hx') ?_
  exact cabin_spread hx (j.mulVecZ (y.field.holAt hx)) (h.thenAtR (v.field.holAt hx')) rel

end Crossing

variable [KShellTheory] [GenericTheory] [IntegrationTheory] [ElemTheory]

abbrev trip (p : Pilot) (a : Pair) := chute p.width a.1

namespace Live
variable {c : X → Pair} (h : Live W S c)
include h

theorem trip_cross : ∃ b, Crossing W S b (fun i => trip p (c i)) := by
  obtain ⟨b, l⟩ := h.line
  refine ⟨b, l.chute_slip, fun hi e => ?_⟩
  have m := Profile.close (W := W) hi e.mem
  rcases e with e | e
  · exact l.chute_face m e
  exact l.chute_end _ e

theorem plate_blank (hi : i ∈ S.dom) : Blank p.width (plated p (c i)).1 :=
  let ⟨_, l⟩ := h.line
  fun _ hx hr => l.gauss (Profile.close hi hx) hr

theorem plate_det (hx : (i, x) ∈ (W.room S).dom) :
    ExactPrice 0 ((plated p (c i)).1 x).det :=
  let ⟨_, l⟩ := h.line; l.gauze_det hx

theorem trip_even (hi : i ∈ S.dom) (e : EvenF (c i).1) : EvenV (trip p (c i)) := by
  obtain ⟨_, l⟩ := h.line
  intro x hx
  refine chute_even W.width (T := x 0) ?_ e ⟨mem_disc_self, subset_kThick hx⟩
  exact ⟨(h.bulk.plays.lit hi).wide.reg.mono (fun _ ht => ht.1),
    fun _ ht => h.sym hi _ ht.1, _, l.pos, fun _ ht => l.close (Profile.close hi ht.1)⟩

theorem plate_even (hi : i ∈ S.dom) (e : EvenF (c i).1) : EvenF (plated p (c i)).1 := by
  obtain ⟨_, C⟩ := h.trip_cross
  intro x hx
  change Rev (gpull (trip p (c i)) (c i).1 x) (gpull (trip p (c i)) (c i).1 (parity x))
  have j := C.jac_even hi (h.trip_even hi e) hx
  simp only [gpull, h.trip_even hi e _ hx]
  exact (j.transpose.mul (e _ (C.cabin_map hi hx))).mul j

end Live

/-! ## Work on a path when the force annihilates slow fields -/

theorem work_sub_right (P F a b) : work P F (a-b) = work P F a - work P F b := by
  rw [work_comm, work_sub, work_comm P a, work_comm P b]

/-- Differentiating the plated metric incurs a gauge, zero at both edges. -/
theorem Live.trip_change {c} (h : Live W slot c) :
    ∃ Y : Patch, LitF W Y ∧ Probe cycle Y 0 0 ∧
      EqOn (fun x => (vary (fun z => plated p (c z))).1 x -
        EE.Spot.lieCov Y (plated p (c 0)).1 x)
      (gpull (trip p (c 0)) (vary c).1) cabin := by
  let φ := fun z => trip p (c z)
  obtain ⟨b, C⟩ : ∃ b, Crossing W slot b φ := h.trip_cross
  let V := varF (fun z x => φ z x - x)
  let Y x := (Cal.Jac (φ 0) x)⁻¹ *ᵥ V x
  have z0 : 0 ∈ slot.dom := zero_mem_delta
  have v : Field W slot _ (fun _ => V) :=
    (Field.diff (g := fun z x => φ z x - x) C.small)
  have y : Field W slot _ (fun z x => (Cal.Jac (φ z) x)⁻¹ *ᵥ V x) := C.invF.mulVec v
  have l : LitF W Y := y.plays.lit z0
  have d x (hx : (0, x) ∈ (W.room slot).dom) :
      HasDifZ (fun z => φ z x) 0 1 (V x) := by
    have e : HasDifZ (fun z => φ z x - x) 0 1 (V x) :=
      (Shoots.of_arc (C.small.arc (Profile.strip_path hx))).dif
    simpa only [sub_add_cancel, add_zero] using e.add (.const x)
  have edge x (hx : Edge x) : Y x = 0 := by
    have k : V x = 0 := (d x (Profile.close z0 hx.mem)).uniq ((HasDifZ.const x).congr
      ((eventually_mem_set.mpr delta_near).mono (fun _ hz => (C.fixed hz hx).symm)))
    dsimp only [Y]
    rw [k, mulVec_zero]
  refine ⟨Y, l, ⟨l.wide.neat, Loop.const _, Loop.const _, fun x e => edge x (.inr e), ?_⟩, ?_⟩
  · intro T m
    rw [edge _ (.inl (srad_face ..)), Pi.zero_apply, zero_smul, zero_smul, add_zero]
  intro x hx
  change difZ (fun z => gpull (φ z) (c z).1 x) 0 1 -
    EE.Spot.lieCov Y (gpull (φ 0) (c 0).1) x = _
  have r := Profile.close (W := W) z0 hx
  have near : ∀ᶠ y in nhdsZ x, (0, y) ∈ (W.room slot).dom :=
    ⟨_, fun _ hy => (W.hall slot).mem_near r hy⟩
  have rel : (fun y => Cal.Jac (φ 0) y *ᵥ Y y) =ᶠ[nhdsZ x] V := by
    filter_upwards [near] with y hy
    dsimp only [Y]
    rw [mulVec_mulVec, mul_nonsing_inv _ (C.det hy).ne_zero.isUnit, one_mulVec]
  have u := chart_variation (slip_joint C.toSlip r)
    (h.bulk.joint_at (C.mem r)) (near.mono d)
  have k := strain_lie (C.hol r) ((C.jacF.neatF z0).holAt hx)
    ((h.bulk.neatF z0).holAt (C.cabin_map z0 hx)) ((v.neatF z0).holAt hx)
    (l.wide.neat.holAt hx) rel
  rw [u, k, add_sub_cancel_right]
  rfl

variable [KBridgeTheory] [WidthTheory] [Cal.ZoomTheory]

theorem Live.path_bill {c} (h : Live W slot c) {F} (f : Film W slot v F) {D}
    (t : Kin.Tests cycle (plated p (c 0)) (F 0) D)
    {U : Profile p} (wide : Live U slot c)
    (r : ∀ Y, LitF U Y → tax D Y = 0) :
    work cycle (send p.width (trip p (c 0)) (F 0)) (vary c) =
      work cycle (F 0) (vary (fun z => plated p (c z))) := by
  obtain ⟨_, C⟩ := h.trip_cross
  obtain ⟨Y, l, y, e⟩ := wide.trip_change
  let a := Kin.gauge (plated p (c 0)) Y 0 0
  have w : work cycle (F 0) a = 0 := (t _ _ _ y).trans (r Y l)
  have b : a.2 = 0 := by
    funext T
    change gaugeKnob _ (fun _ => 0) (fun _ => 0) T = 0
    rw [gaugeKnob, difZ_const, zero_smul, zero_smul, zero_smul, zero_smul]
    simp
  refine Eq.trans (C.bill (i := 0) (a' := vary (fun z => plated p (c z)) - a)
    zero_mem_delta f (h.diff.bulk.neatF zero_mem_delta) e ?_) ?_
  · rw [Prod.snd_sub, b, sub_zero]
    rfl
  rw [work_sub_right, w, sub_zero]

end

/-!
## The complete relay load

Feed a play signal and/or requested defect. Rebalance the signal
against the received defect so the radial completion conditions
hold. Use also constant-row variations to set two remaining
degrees of freedom.

The formulas for the operation are pointwise in a single cabin;
they do not depend on the width profile.
-/

open ZoomCalc Kin Kin.Rock AxK Kiosk Tile Set Ext Kin.Slab StageFloor Filter
open Tram hiding tempo
open Matrix

variable [Request] [Design] [Block]

def constant (r : Row) : Pair := (0, stripe (fun _ => r))

namespace Parcel

variable (N : Panel)

def force (a : Pair) (D : Patch) : Patch :=
  receive (trip N.q a) D

variable (M : Marks) (a : Pair)

def command (D : Patch) :=
  demand M a.2 (owed (force N a D) a.2)

variable (k : Signal) (D : Patch)

def order :=
  rebalance N M a k (command N M a D)

def response :=
  stateRead N M (plated N.q a) (initial N M a) (order N M a k D)

def cash : Row :=
  (response N M a k D (constant (1, 0)), response N M a k D (constant (0, 1)))

def weight :=
  stamp N M (plated N.q a) (initial N M a) (order N M a k D)

def parcel :=
  completion (plated N.q a) (force N a D) (weight N M a k D) (cash N M a k D)

/-- Relay load. -/
def load :=
  send N.q.width (trip N.q a) (parcel N M a k D)

end Parcel

open Parcel

variable [AxK.Theory]
variable {X X' : Type} [Reps X X'] {S : Tile X}
variable {N : Panel} {M : Marks} {W : Profile N.q} {v : ℝ}

theorem film_constant [ArcTheory] [KmanTheory] {r} (hr : Price v r) :
    Film W S v (fun _ => constant r) :=
  ⟨.zero, stripe_cell (.const hr), fun _ _ _ => isSymm_zero⟩

structure Order (N : Panel) (M : Marks) (W : Profile N.q) (S : Tile X) (v : ℝ)
    (c : X → Pair) (k : X → Signal) (D : X → Patch) : Prop extends Broadcast N M W S c where
  music : Music M W S v k
  defect : Field W S v D
  short {i : X} : i ∈ S.dom → ShortF (3 + 5.8*mon N.q.width) (D i)

-- Common background here.

set_option linter.unusedSectionVars false
variable [ArcTheory] [GenericTheory] [IntegrationTheory] [ElemTheory]
variable [KmanTheory] [KBridgeTheory] [KShellTheory] [SS.ToolsTheory]

namespace Order
variable {c : X → Pair} {k : X → Signal} {D : X → Patch}
  (H : Order N M W S v c k D) {i : X}
include H

theorem force_field : Field W S v (fun i => force N (c i) (D i)) :=
  let ⟨_, C⟩ := H.trip_cross
  C.receive_field H.defect

theorem music_cell :
    Music M W S (v-10*life) (fun i => order N M (c i) (k i) (D i)) := by
  have g := H.bright.demand_cell H.ticket.toPermit (H.bright.owed_cell H.force_field)
  have h := H.rebalanced H.music (g.mono (by price []))
  exact h

theorem cash_cell : S.Cell (v-20*life) (fun i => cash N M (c i) (k i) (D i)) := by
  have g r (hr : Price 0 r) := H.ticket.state_cell H.plate H.start_cell H.music_cell
    (film_constant hr)
  exact ((g (1, 0) (Price.one.pair .zero)).pair
    (g (0, 1) (Price.zero.pair .one))).mono (by price [])

theorem fit_at {r : K} (lo : 3 + 0.4*mon N.q.width ≤ r) (high : r ≤ 3 + 6*mon N.q.width)
    (short : ∀ i ∈ S.dom, ShortF r (force N (c i) (D i))) :
    Fit W S (v-20*life) r (fun i => plated N.q (c i))
      (fun i => force N (c i) (D i))
      (fun i => weight N M (c i) (k i) (D i)) := by
  have hr : r ∈ Ioo 3 4 := by
    refine ⟨by linarith only [lo, mon_pos N.q.width], lt_of_le_of_lt high ?_⟩
    have : mon N.q.width < 1/6 := by zprice +sign [W.width]
    linarith only [this]
  have g := H.ticket.stamp_field H.plate H.start_cell H.music_cell
  exact {
    toBright := H.plate
    range := hr
    lane := fun _ h => ⟨subset_kThick ⟨h.1, h.2.trans hr.2.le⟩, by
      change _ - 3 ≤ 8 * mon N.q.width
      linarith only [h.2, high, mon_pos N.q.width]⟩
    invert := fun hx => (H.plate_det hx).low
    blank := H.plate_blank
    tab := H.force_field.mono (by price [])
    credit := g.mono (by price [])
    symmetric := fun _ _ _ => stamp_sym H.ticket.reader ..
    short_tab := fun hi => short _ hi
    short_credit := fun _ _ _ h => stamp_dry _ _ _ (.inr (lo.trans h))
    inner := fun _ _ _ => stamp_dry _ _ _ (.inl (srad_face ..))
    settled := fun hi => H.ticket.resolved H.plate H.start_cell H.music_cell hi
      (H.plate_blank hi) (H.balanced H.music hi (command N M _ _))
  }

theorem fit :
    Fit W S (v-20*life) (3 + 5.9*mon N.q.width) (fun i => plated N.q (c i))
      (fun i => force N (c i) (D i))
      (fun i => weight N M (c i) (k i) (D i)) := by
  have w := mon_pos N.q.width
  obtain ⟨_, C⟩ := H.trip_cross
  refine H.fit_at (by linarith only [w]) (by linarith only [w]) (fun _ hi =>
    C.receive_short hi (H.short hi) (by linarith only [w]) ?_)
  ring_nf
  zprice []

variable [WidthTheory] [Cal.ZoomTheory] [EE.Theory]

theorem plated_film :
    Film W S (v-22*life) (fun i => parcel N M (c i) (k i) (D i)) := by
  have a := H.fit.completed (H.cash_cell.mono (by price []))
  exact a.mono (by price [])

theorem load_film :
    Film W S (v-22*life) (fun i => load N M (c i) (k i) (D i)) :=
  let ⟨_, C⟩ := H.trip_cross
  C.send_film H.plated_film

theorem load_short (hi : i ∈ S.dom) :
    ShortF (3 + 6*mon N.q.width) (load N M (c i) (k i) (D i)).1 := by
  obtain ⟨_, C⟩ := H.trip_cross
  refine C.send_short (F := parcel N M (c i) (k i) (D i)) hi (H.fit.bulk_stop hi)
    (by linarith only [mon_pos N.q.width]) ?_
  ring_nf
  zprice []

theorem signal_short (hi : i ∈ S.dom) (d : D = fun _ => 0) :
    ShortF (3 + mon N.q.width) (load N M (c i) (k i) (D i)).1 := by
  obtain ⟨_, C⟩ := H.trip_cross
  have w := mon_pos N.q.width
  have f := H.fit_at le_rfl (by linarith only [w]) (fun _ _ _ _ _ => by
    simp only [d, force, receive, Pi.zero_apply, mulVec_zero, smul_zero])
  refine C.send_short (F := parcel N M (c i) (k i) (D i)) hi (f.bulk_stop hi)
    (by linarith only [w]) ?_
  ring_nf
  zprice []

theorem plated_tests (hi : i ∈ S.dom) :
    Kin.Tests cycle (plated N.q (c i)) (parcel N M (c i) (k i) (D i))
      (force N (c i) (D i)) :=
  fun _ _ _ t => H.fit.gauge_work hi t.field t.alpha t.beta t.trace _

theorem load_tests (hi : i ∈ S.dom) :
    Kin.Tests cycle (c i) (load N M (c i) (k i) (D i)) (D i) :=
  let ⟨_, C⟩ := H.trip_cross
  C.tests hi H.plated_film (H.bulk.neatF hi) (H.defect.neatF hi) (H.plated_tests hi)

theorem load_even (hi : i ∈ S.dom) (e : EvenF (c i).1) (d : EvenV (D i)) :
    EvenPair (load N M (c i) (k i) (D i)) := by
  obtain ⟨_, C⟩ := H.trip_cross
  refine ⟨C.send_even (F := parcel N M (c i) (k i) (D i)) hi (H.trip_even hi e)
    (H.fit.bulk_even hi (H.plate_even hi e) (C.receive_even hi (H.trip_even hi e) d)
      (stamp_even H.ticket.reader _ _ _)), ?_⟩
  intro T n
  rfl

end Order

namespace Lit
variable {p : Pilot} {U : Profile p} {a b : Pair}

theorem static_film (h : Lit U a) : ∃ v, Film U slot v (fun _ => a) :=
  let ⟨_, c⟩ := h.cost; ⟨_, h.film c⟩

theorem add (h : Lit U a) (k : Lit U b) : Lit U (a+b) :=
  let ⟨_, c⟩ := h.static_film
  let ⟨_, d⟩ := k.static_film
  ((c.mono (min_le_left ..)).add (d.mono (min_le_right ..))).plays.lit zero_mem_delta

theorem sub (h : Lit U a) (k : Lit U b) : Lit U (a-b) :=
  let ⟨_, c⟩ := h.static_film
  let ⟨_, d⟩ := k.static_film
  ((c.mono (min_le_left ..)).sub (d.mono (min_le_right ..))).plays.lit zero_mem_delta

theorem smul (h : Lit U a) (s : K) : Lit U (s • a) :=
  let ⟨_, c⟩ := h.static_film
  let ⟨_, k⟩ := exists_price s
  (c.smul (.const k)).plays.lit zero_mem_delta

end Lit

theorem lit_constant (r) : Lit W (constant r) :=
  let ⟨_, h⟩ := exists_price r
  (film_constant (S := slot) h).plays.lit zero_mem_delta

theorem split_constant (r : Row) :
    constant r = r.1 • constant (1, 0) + r.2 • constant (0, 1) := by
  unfold constant
  refine Prod.ext (by simp) ?_
  funext T
  simp [stripe]

variable [WidthTheory] [Cal.ZoomTheory] [EE.Theory]

namespace Order

variable {c : X → Pair} {k : X → Signal} {D : X → Patch}
variable (H : Order N M W S v c k D)
variable {i : X} (hi : i ∈ S.dom)

include H hi

theorem response_add {a b} (h : Lit W a) (g : Lit W b) :
    response N M (c i) (k i) (D i) (a+b) =
      response N M (c i) (k i) (D i) a + response N M (c i) (k i) (D i) b :=
  (H.ticket.explore H.plate H.start_cell H.music_cell hi).add h g

theorem response_smul {a} (h : Lit W a) (s : K) :
    response N M (c i) (k i) (D i) (s • a) =
      s * response N M (c i) (k i) (D i) a :=
  (H.ticket.explore H.plate H.start_cell H.music_cell hi).smul h s

theorem row_pay {a} (h : Lit W a) (clean : Clean N.q.width a.1)
    {r} (row : ∀ t, (a.2 t).2 = r) :
    work cycle (parcel N M (c i) (k i) (D i)) a = response N M (c i) (k i) (D i) a := by
  let b := a - constant r
  have bl : Lit W b := h.sub (lit_constant r)
  have flat : Flat b := fun t => by
    change (a.2 t).2 - r = 0
    rw [row, sub_self]
  have val : spend (weight N M (c i) (k i) (D i)) b.1 =
      response N M (c i) (k i) (D i) b :=
    H.ticket.pay_flat H.plate H.start_cell H.music_cell hi bl flat
  rw [show b.1 = a.1 from sub_zero _] at val
  rw [parcel, H.fit.clean_work hi h.wide.sym clean row, val]
  refine Eq.trans ?_ ((H.response_add hi bl (lit_constant r)).symm.trans
    (congrArg _ (sub_add_cancel ..)))
  rw [split_constant r, H.response_add hi ((lit_constant _).smul _) ((lit_constant _).smul _),
    H.response_smul hi (lit_constant _), H.response_smul hi (lit_constant _)]
  dsimp only [cash]
  rw [mul_comm r.1, mul_comm r.2]

omit H hi in
theorem spend_hours {u} {g} (h : W.hour.Cell u g) :
    ∃ f : K → K, ∃ a, W.hour.Cell (-life+u) f ∧ ∀ t, HasDifZ f t 1 (g t - a) := by
  have k : (W.desk slot).Cell u (fun z => g z.2) := h.comp .snd
  have p : (W.desk slot).Cell u (fun z => g z.2 - ave g) :=
    k.sub (k.ave.comp .fst)
  refine ⟨_, ave g,
    (p.slitting (fun _ _ => (ave_sub ..).trans (by rw [ave_const, sub_self]))).at_i zero_mem_delta,
    slit_hd (a := fun t => g t - ave g) (p.at_i zero_mem_delta).lifts⟩

omit H in
theorem lease (B : Live W S c) {a} (h : Lit W a) :
    ∃ α β r u, W.hour.Cell u α ∧ W.hour.Cell u β ∧
      ∀ t, difZ (held (c i).2 α β) t 1 = (a.2 t).2 - r := by
  obtain ⟨_, g⟩ := h.static_film
  have m := g.row.at_i zero_mem_delta
  obtain ⟨x, s, hx, dx⟩ := spend_hours m.fst
  obtain ⟨y, r, hy, dy⟩ := spend_hours m.snd
  have f := (B.bright.grip_cell ((hx.pair hy).comp .snd)).at_i hi
  refine ⟨_, _, (s, r), _, f.fst, f.snd, fun t => ?_⟩
  rw [funext (held_grip (B.bright.beat hi) (fun t => (x t, y t)))]
  exact ((dx t).pair (dy t)).difZ

variable {U : Profile N.q} (B : Live U S c)
variable (z : ∀ Y, LitF U Y → tax (force N (c i) (D i)) Y = 0)
include z B

theorem off : command N M (c i) (D i) = 0 := by
  have g r : LitF U (baton (c i).2 r) :=
    let ⟨_, p⟩ := exists_price r
    (B.bright.baton_field (.const p)).plays.lit hi
  rw [command, owed, z _ (g _), z _ (g _)]
  exact demand_zero _ _

theorem envelope_pay (q : U.q ≤ W.q)
    {a} (h : Lit W a) (slow : Lit U a) (clean : Clean N.q.width a.1) :
    work cycle (parcel N M (c i) (k i) (D i)) a = response N M (c i) (k i) (D i) a := by
  obtain ⟨α, β, r, u, hx, hy, row⟩ := lease hi B slow
  have m : W.hour.Map U.hour (fun t => t) := {
    lifts := .id
    mem := fun _ _ => trivial
    path := fun ⟨p, _, g⟩ => ⟨p, _, fun _ h => disc_anti (q _) (g h)⟩
    sync := fun e => e
  }
  obtain ⟨f, l, cl, eq, r', rd⟩ :=
    H.ticket.swings H.plate H.start_cell H.music_cell hi (H.plate_blank hi)
      (hx.comp m) (hy.comp m)
  have field : Field U S u (fun _ => swingField α β) :=
    swing_field (α := fun _ => α) (β := fun _ => β) (hx.comp .snd) (hy.comp .snd)
  have free := z _ (field.plays.lit hi)
  have a0 : work cycle (parcel N M (c i) (k i) (D i)) f = 0 :=
    (H.fit.swing_work hi (field.neatF hi) (hour_loop hx.toVal) (hour_loop hy.toVal)
      (fun _ _ => rfl) eq r' _).trans free
  have b0 : response N M (c i) (k i) (D i) f = 0 := by
    refine rd.trans ((H.balanced H.music hi (command N M _ _) _).trans ?_)
    rw [H.off hi B z, zero_dotProduct]
  have e := H.row_pay hi (h.sub l) (clean.sub cl) (r := r) (fun t => by
    change _ - (f.2 t).2 = _
    rw [r', show (plated N.q (c i)).2 = (c i).2 from rfl, row, sub_sub_cancel])
  rw [work_sub_right, a0, sub_zero] at e
  have g := H.response_add hi (h.sub l) l
  rw [sub_add_cancel, b0, add_zero] at g
  exact e.trans g.symm

end Order

/-- Relay load identity at fixed signal along a calibration family,
even with a defect when that defect annihilates the slow fields. -/
theorem Order.record_hd {c k D} (H : Order N M W slot v c (fun _ => k) D)
    {U : Profile N.q} (q : U.q ≤ W.q) (wide : Live U slot c)
    (z : ∀ Y, LitF U Y → tax (D 0) Y = 0) :
    HasDifZ (fun t => record N (c t) k) 0 1 (work cycle (load N M (c 0) k (D 0)) (vary c)) := by
  obtain ⟨_, C⟩ := wide.trip_cross
  have j : 0 ∈ slot.dom := zero_mem_delta
  have g : ∀ Y, LitF U Y → tax (force N (c 0) (D 0)) Y = 0 :=
    C.quiet j (H.defect.neatF j) z
  have clean := blank_variation H.plate.toFilm.path (fun _ jt => H.plate_blank jt)
  rw [load, H.path_bill H.plated_film (H.plated_tests j) wide g,
    H.envelope_pay j wide g q (H.plate.diff.plays.lit j)
      (wide.plate.diff.plays.lit j) clean, response, order,
    H.off j wide g]
  exact H.envelope H.music

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Paneling
