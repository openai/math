module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseOpens
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Compass
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.UniformZ.BRawRegular
import Mathlib.Analysis.Real.Pi.Bounds
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.AxK.ExteriorEllAxialKAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.Fast
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Arch.ArchCanvas
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Arch.Probe

/-!
# Setting the arch canvas

For `CanvasTheory` (ADS rgeo). In physical space we have shot
the arch beams (in metrics which needn't be axially symmetric).

* Basic scale, domain and chart facts.
* Meridian comparison with the reference picture; in particular
  the label conormal (the **latch**) and its two-dimensional
  area interpretation, up to tiny errors. Each side stays
  clear of the midplane and the rotation axis.
* Entry from the meridian: use the two free parameters to
  absorb arbitrary time and longitude.
* Inverse-chart guarantees `Grain`, using room in the aperture.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Arch.Canvas

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open scoped Probe KSolve

open Ultra Filter Set ZoomCalc AxK DSL Forge
open Geod hiding fee
open ZoomCalc.Cart ZoomCalc.BigZ
open scoped Matrix ZoomCalc.Fast

-- In chart calculations we use launches only through the API.

attribute [local irreducible] Forge.fly Forge.chart difZ iterZ

variable [Request] [Design] [Block] [Zoom]
variable {f : Forge K} {dw : ℝ} {C E : K} (H : f.Strung dw C E)
  {i : Beam} {g g' : Background K} {a b : Coord K}

section
include H
/-! ## Scales and chart domain -/

lemma dial : 0 < f.d ∧ f.d ≤ 0.5 := ⟨H.d_pos, H.d_le⟩

lemma pos (q : ℚ) : 0 < f.d ^ s q := pow_pos H.d_pos _

lemma toe_pos : 0 < f.toe := pos H _

lemma w_pos : 0 < f.w := pos H _

lemma range_pos : 0 < f.range := pos H _

lemma run_range (ha : f.runs a) : |a.1 2| ≤ f.breadth :=
  ha.1.trans (by unfold Forge.range breadth; ksolve (dial := dial H) [])

lemma run_span (ha : f.runs a) : a.2 ∈ f.span :=
  ⟨le_trans (by ksolve [toe_pos H]) ha.2.1, le_trans ha.2.2 (by ksolve [toe_pos H])⟩

lemma apron_runs (ha : f.apron a) : f.runs a :=
  ⟨le_trans ha.1 (by ksolve [range_pos H]),
    le_trans (by ksolve [toe_pos H]) ha.2.1,
    le_trans ha.2.2 (by ksolve [toe_pos H])⟩

lemma trajectory (i : Beam) (ha : f.runs a) : f.Trajectory i.copy a.1 a.2 :=
  H.traj (run_range H ha) (run_span H ha)

lemma needle (i : Beam) (ha : f.runs a) : f.Needle i.copy (a.1 2) a.2 :=
  H.needle (run_range H ha) (run_span H ha)

end

section
omit [Request] [Design] [Block] in
private lemma chord {x y p q t : K} (hx : x ∈ Icc p q) (hy : y ∈ Icc p q)
    (ht : t ∈ Icc 0 1) : x + t*(y-x) ∈ Icc p q := by
  rw [show x + t*(y-x) = (1-t) • x + t • y by simp only [smul_eq_mul]; ring]
  exact convex_Icc p q hx hy (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel ..)

lemma run_chord (ha : f.runs a) (hb : f.runs b) (t : K) (ht : t ∈ Icc 0 1) :
    f.runs (a + t • (b-a)) :=
  ⟨abs_le.mpr (chord (abs_le.mp ha.1) (abs_le.mp hb.1) ht),
    chord ha.2 hb.2 ht⟩

lemma apron_chord (ha : f.apron a) (hb : f.apron b) (t : K) (ht : t ∈ Icc 0 1) :
    f.apron (a + t • (b-a)) :=
  ⟨abs_le.mpr (chord (abs_le.mp ha.1) (abs_le.mp hb.1) ht),
    chord ha.2 hb.2 ht⟩

end

section
variable [GenericTheory]
omit [Request] [Design] [Block] in
lemma launch_bound (a : Coord K) (j) : |a.1 j| ≤ size a :=
  le_trans (abs_apply_le_size a.1 j) (size_fst_le a)

omit [Request] [Design] [Block] in
lemma launch_gap (a b : Coord K) (j) : |a.1 j - b.1 j| ≤ size (a-b) :=
  launch_bound (a-b) j

omit [Request] [Design] [Block] in
lemma time_gap (a b : Coord K) : |a.2 - b.2| ≤ size (a-b) :=
  (size_k _).symm.trans_le (size_snd_le (a-b))

include H
lemma run_ball (ha : f.apron a) (h : size (b-a) ≤ f.d^s 617.7) : f.runs b := by
  have h1 : size (b-a) ≤ f.range / 2 :=
    h.trans (by unfold Forge.range; ksolve (dial := dial H) [])
  have h2 : size (b-a) ≤ f.toe / 2 :=
    h.trans (by unfold toe; ksolve (dial := dial H) [])
  refine ⟨?_, ?_, ?_⟩
  · ksolve [ha.1, (launch_gap b a 2).trans h1]
  · ksolve [ha.2.1, (time_gap b a).trans h2]
  · ksolve [ha.2.2, (time_gap b a).trans h2]
end

include H in
lemma charge (q : ℚ) : ExactPrice (fee dw q) (f.d ^ s q) := by
  rw [fee, mul_comm]; exact H.exact_d.pow _

section
variable [GenericTheory]
include H
lemma ball_event (q : ℚ) (a : Coord K) :
    ∀ᶠ b in nhdsZ a, size (b-a) ≤ f.d ^ s q := by
  filter_upwards [disc_mem_nhdsZ (fee dw q)] with b hb
  simpa only [abs_of_nonneg (size_nonneg _), abs_of_pos (pos H _)] using
    ((high_size.mpr hb).abs_lt (charge H q).low).le

lemma run_event (ha : f.apron a) : ∀ᶠ b in nhdsZ a, f.runs b :=
  (ball_event H _ a).mono (fun _ => run_ball H ha)

end

/-! ## Longitude deck -/

section
omit [Request] [Design] [Block]

lemma pi_lo : (3 : K) < K.pi := by
  simpa only [K.pi, map_ofNat] using K.real_strictMono Real.pi_gt_three

lemma pi_hi : K.pi < 16/5 := by
  have h : Real.pi < 16/5 := by linarith [Real.pi_lt_d2]
  simpa only [K.pi, map_div₀, map_ofNat] using K.real_strictMono h

private lemma pi_pos : 0 < 2 * K.pi := by ksolve [pi_lo]

lemma reduce (x y : K) : ∃ z, loop z ∧ |(x + z) - y| ≤ K.pi := by
  obtain ⟨n, hn, h⟩ := IntK.exists_nearest ((y-x)/(2*K.pi))
  refine ⟨n*(2*K.pi), by rwa [loop, mul_div_cancel_right₀ _ pi_pos.ne'], ?_⟩
  rw [div_sub' pi_pos.ne', abs_div, abs_of_pos pi_pos, div_le_iff₀ pi_pos] at h
  ksolve [h]

lemma wind {x y : K} (h : loop (x-y)) (b : |x-y| ≤ 4) : x = y := by
  unfold loop at h
  rcases lt_trichotomy ((x-y)/(2*K.pi)) 0 with l|l|l
  · ksolve [pi_lo, b, h.add_one_le .zero l]
  · ksolve [pi_lo, l]
  · ksolve [pi_lo, b, IntK.zero.add_one_le h l]

lemma turn_time (a : Coord K) (z : K) : (a + Forge.rot z).2 = a.2 := add_zero _
lemma turn_angle (a : Coord K) (z : K) : (a + Forge.rot z).1 1 = a.1 1 + z := rfl
lemma turn_width (a : Coord K) (z : K) : (a + Forge.rot z).1 2 = a.1 2 := add_zero _

variable [AxK.Theory]
open Turnover

lemma sided_linear (b : Bool) (x : K4) : sided b x = turn b *ᵥ x := by
  cases b
  · exact (Matrix.one_mulVec _).symm
  · exact (revM_mulVec _).symm

private lemma trivial_motion (b : Bool) {z : K} (hz : loop z) :
    motion b b 0 z = ⟨1, 0⟩ := by
  have h := IntK.wave_eq_one hz
  rw [KC.wave, mul_div_cancel₀ _ pi_pos.ne'] at h
  have hc : K.cos z = 1 := by simpa using congrArg KC.re h
  have hs : K.sin z = 0 := by simpa using congrArg KC.im h
  have hr : rotM z = 1 := by
    rw [← rotM_zero]
    simp [rotM, hc, hs]
  have ht : turn b * turn b = 1 := by cases b <;> simp [turn, revM_mul_self]
  simp [motion, sided_linear, hr, ht]

end

lemma run_turn (ha : f.runs a) (z : K) : f.runs (a + Forge.rot z) := by
  rwa [runs, turn_width, turn_time]

section
variable [AxK.Theory] [SpoolTheory] (hg : f.Season C E g)
include H hg
open Turnover

private lemma fly_turn (ha : f.runs a) {z : K} (hz : loop z) :
    f.fly i.copy i.south g (a + Forge.rot z) = f.fly i.copy i.south g a := by
  have h := (H.usable i.copy i.south).echo (south' := i.south) (t := 0) (z := z) hg hg ha
  rw [trivial_motion _ hz] at h
  simpa [Forge.rot, Motion.phase, Motion.pos] using
    h (fun _ _ => Eventually.of_forall (by simp [Motion.pos]))

lemma shift {x} (ha : f.reads i g x a) {z : K} (hz : loop z) :
    f.reads i g x (a + Forge.rot z) :=
  ⟨run_turn ha.1 z, (congrArg Prod.fst (fly_turn H hg ha.1 hz)).trans ha.2⟩

lemma cycle (ha : f.runs a) {z : K} (hz : loop z) :
    f.lineVelAt i g (a + Forge.rot z) = f.lineVelAt i g a :=
  congrArg (Geod.vel g) (fly_turn H hg ha hz)

end

/-! ## Looking through Spool's actual launches -/

lemma single (hg : f.Season C E g) : f.Cycle C E (fun _ => g) :=
  ⟨fun _ => hg, hg.width.imp (fun _ hu => hu.pre_snd)⟩

section
variable [SpoolTheory] (hg : f.Season C E g)
include H hg

lemma flight (i : Beam) (ha : f.runs a) : f.Flight i.copy i.south g a :=
  (H.usable ..).flight hg ha

lemma lifts_line (i : Beam) : LiftsOn (f.lineAt i g) {a | f.runs a} :=
  let inj : LiftsOn (fun a => ((0 : K), a)) {a | f.runs a} :=
    (LiftsOn.const 0).pair .id
  let hl := (H.usable i.copy i.south).lifts (single hg)
  let w := hl.fst.comp inj (fun _ ha => ha)
  w

lemma hol_line (i : Beam) (ha : f.runs a) : HolAt (f.lineAt i g) a :=
  (flight H hg i ha).hol.fst.fst

variable [GenericTheory]
lemma by_base (i : Beam) (ha : f.runs a) :
    size (f.lineAt i g a - f.lineAt i f.g a) ≤ f.d ^ s 648 :=
  let r := f.pass i.copy i.south g a - f.pass i.copy i.south f.g a
  le_trans (size_fst_le r.1) (le_trans (size_fst_le r) (flight H hg i ha).close)

end

include H in
lemma base [GenericTheory] : f.Season C E f.g := by
  refine ⟨H.base, ?_, _, H.toCrafted.toPrimed.width⟩
  intro x _ j _ v _
  rw [sub_self, show (0 : Background K) = fun _ => 0 from rfl,
    iterZ_const_zero, size_zero]
  exact (pos H _).le

/-! ## Differential of the shooting map

In the four basis directions (`Wing.unit`) this is the matrix in the
definition of the latch. In particular, we have quantitative invertibility.
-/

section
omit [Request] [Design] [Block]

private lemma unpack_sum (v : K4) : unpack v = ∑ j, v j • Wing.unit j := by
  ext <;> simp [unpack, Wing.unit, Prod.fst_sum, Prod.snd_sum]

private lemma unpack_surjective : Function.Surjective unpack := by
  intro a
  exact ⟨pack a.1 a.2, by simp only [unpack, pack, Fin.snoc_castSucc, Fin.snoc_last, Prod.mk.eta]⟩

variable [GenericTheory]

lemma unpack_size (v : K4) : size (unpack v) ≤ size v :=
  size_prod_le (size_pi_le_iff.mpr (fun j => size_apply_le v j.castSucc))
    (size_apply_le v (Fin.last _))

lemma unit_size (j : Fin 4) : size (Wing.unit j) ≤ 1 := by
  have : Wing.unit j = unpack (Pi.single j 1) := by
    simp [Wing.unit, unpack, Pi.single_apply]
  rw [this]
  apply (unpack_size _).trans
  rw [size_single, size_k, abs_one]

end

abbrev jac (f : Forge K) (i : Beam) (g : Background K) (a : Coord K) :=
  f.spanJac i.copy i.south g a

section
variable [SpoolTheory] (hg : f.Season C E g) (i : Beam)
include H hg

lemma jac_unit (ha : f.runs a) : IsUnit (jac f i g a).det :=
  isUnit_iff_ne_zero.mpr
    (abs_pos.mp ((pos H _).trans_le (flight H hg i ha).det))

variable [ArcTheory]

lemma jac_entry (ha : f.runs a) (j k : Fin 4) :
    jac f i g a j k = difZ (f.lineAt i g) a (Wing.unit k) j := by
  have h : HolAt (f.fly i.copy i.south g) a := (flight H hg i ha).hol.fst
  exact (congrFun (h.hasDifZ (Wing.unit k)).fst.difZ j).symm

lemma jac_vec (ha : f.runs a) (v : K4) :
    jac f i g a *ᵥ v = difZ (f.lineAt i g) a (unpack v) := by
  have h := hol_line H hg i ha
  ext j
  rw [unpack_sum, h.difZ_dir_sum, Finset.sum_apply]
  change ∑ k, jac f i g a j k * v k = _
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [jac_entry H hg i ha, h.difZ_dir_smul]
  exact mul_comm ..

lemma jac_back (ha : f.runs a) (v : K4) :
    difZ (f.lineAt i g) a (unpack ((jac f i g a)⁻¹ *ᵥ v)) = v := by
  rw [← jac_vec H hg i ha, Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv _ (jac_unit H hg i ha), Matrix.one_mulVec]

lemma latch (ha : f.runs a) (v : Coord K) :
    f.latch i g a ⬝ᵥ difZ (f.lineAt i g) a v = v.1 2 := by
  obtain ⟨u, rfl⟩ := unpack_surjective v
  rw [← jac_vec H hg i ha]
  change ((jac f i g a)⁻¹ *ᵥ _) 2 = _
  rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (jac_unit H hg i ha), Matrix.one_mulVec]
  rfl

lemma dif_pos (ha : f.runs a) (v) :
    difZ (f.lineAt i g) a v = (difZ (f.pass i.copy i.south g) a v).1.1 :=
  ((flight H hg i ha).hol.hasDifZ v).fst.fst.difZ

lemma dif_time (ha : f.runs a) :
    difZ (f.lineAt i g) a (0,1) = f.lineVelAt i g a := by
  have h := flight H hg i ha
  have hx : HolAt (f.fly i.copy i.south g) a := h.hol.fst
  exact (hx.hasDifZ (0,1)).fst.difZ.trans h.time

variable [GenericTheory]

lemma dif_size (ha : f.runs a) {v} (hv : size v ≤ 1) :
    size (difZ (f.lineAt i g) a v) ≤ (f.d ^ s 612)⁻¹ := by
  rw [dif_pos H hg i ha]
  exact (size_fst_le _).trans ((size_fst_le _).trans ((flight H hg i ha).first v hv))

lemma jac_size (ha : f.runs a) :
    size (jac f i g a) ≤ (f.d ^ s 612)⁻¹ := by
  refine size_matrix_le_iff.mpr fun j k => ?_
  rw [jac_entry H hg i ha]
  exact (size_apply_le ..).trans (dif_size H hg i ha (unit_size k))

lemma jac_inv (ha : f.runs a) :
    size (jac f i g a)⁻¹ ≤ (f.d ^ s 613)⁻¹ := by
  rodprobe (dial H) [jac_size H hg i ha, (flight H hg i ha).det]

lemma dif_near (ha : f.runs a) {v} (hv : size v ≤ 1) :
    size (difZ (f.lineAt i g) a v - difZ (f.lineAt i f.g) a v) ≤ f.d ^ s 648 := by
  rw [dif_pos H hg i ha, dif_pos H (base H) i ha]
  let r := difZ (f.pass i.copy i.south g) a v - difZ (f.pass i.copy i.south f.g) a v
  exact (size_fst_le r.1).trans ((size_fst_le r).trans ((flight H hg i ha).close_diff v hv))

end

section
omit [Request] [Design] [Block]
variable [GenericTheory]
variable {A B : Type}
  [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
  [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]

lemma normalize (v : A) : ∃ u : A, size u ≤ 1 ∧ size v • u = v := by
  by_cases hv : v = 0
  · exact ⟨0, by rw [size_zero]; exact zero_le_one, by rw [smul_zero, hv]⟩
  have h := size_pos.mpr hv
  refine ⟨(size v)⁻¹ • v, ?_, smul_inv_smul₀ h.ne' v⟩
  rw [size_smul, abs_of_pos (inv_pos.mpr h), inv_mul_cancel₀ h.ne']

lemma stretch_dif [ArcTheory] {f : A → B} {a} (hx : HolAt f a)
    {L : K} (bd : ∀ u, size u ≤ 1 → size (difZ f a u) ≤ L) (v) :
    size (difZ f a v) ≤ size v * L := by
  obtain ⟨u, hu, e⟩ := normalize v
  conv_lhs => rw [← e, hx.difZ_dir_smul, size_smul, abs_of_nonneg (size_nonneg _)]
  exact mul_le_mul_of_nonneg_left (bd u hu) (size_nonneg _)

end

/-! ## Comparing across the midplane -/

section
omit [Request] [Design] [Block]
variable [AxK.Theory] (b : Bool)

lemma side_rev (x : K4) : sided b (sided b x) = x := by
  cases b; exact rfl; exact rev_rev x

lemma side_sub (x y : K4) : sided b (x-y) = sided b x - sided b y := by
  simp only [sided_linear, Matrix.mulVec_sub]

omit [AxK.Theory] in
lemma side_abs (x : K4) (j) : |sided b x j| = |x j| := by
  cases b
  · rfl
  · fin_cases j
    · exact abs_neg _
    · rfl
    · exact abs_neg _
    · exact abs_neg _

omit [AxK.Theory] in
lemma side_size [GenericTheory] (x : K4) : size (sided b x) = size x := by
  apply le_antisymm
  · refine size_vector_le_iff.mpr fun j => (side_abs ..).trans_le (abs_apply_le_size ..)
  · refine size_vector_le_iff.mpr fun j =>
      (side_abs b x j).symm.trans_le (abs_apply_le_size ..)

lemma side_diff [GenericTheory] (x y : K4) :
    size (sided b x - sided b y) = size (x-y) := by
  rw [← side_sub, side_size]

lemma side_hol (x : K4) : HolAt (sided b) x := by
  cases b
  · exact HolAt.id
  · exact ⟨0, hol_rev.mono (subset_univ _)⟩

lemma side_dif [ArcTheory] (x v : K4) : difZ (sided b) x v = sided b v := by
  rw [show sided b = (Turnover.turn b).mulVecLin from funext (sided_linear b)]
  simpa only [difZ_id] using (HolAt.id (x := x)).difZ_linear (Turnover.turn b).mulVecLin v

end

section
variable [AxK.Theory] [GenericTheory] [SpoolTheory]
include H

lemma around_core (ha : f.runs a) :
    ∀ᶠ b in nhdsZ a, sided i.south (f.lineAt i f.g b) = f.chart i.copy b := by
  filter_upwards [(flight H (base H) i ha).launches rfl] with b hb
  rw [lineAt, hb]
  unfold chart
  exact side_rev _ _

lemma at_core (ha : f.runs a) :
    sided i.south (f.lineAt i f.g a) = f.chart i.copy a :=
  let h := of_eventually_nhdsZ (around_core H (i := i) ha)
  h

lemma by_core (hg : f.Season C E g) (i : Beam) (ha : f.runs a) :
    size (sided i.south (f.lineAt i g a) - f.chart i.copy a) ≤ f.d ^ s 648 := by
  rw [← at_core H (i := i) ha, side_diff]
  exact by_base H hg i ha

lemma time (hg : f.Season C E g) (i : Beam) (ha : f.runs a) :
    |sided i.south (f.lineAt i g a) 0 - a.1 0| ≤ 11 :=
  (abs_sub_le _ (f.chart i.copy a 0) _).trans
    ((add_le_add
      (show |(sided i.south (f.lineAt i g a) - f.chart i.copy a) 0| ≤ f.d ^ s 648 from
        (abs_apply_le_size ..).trans (by_core H hg i ha))
      (trajectory H i ha).time).trans (by ksolve (dial := dial H) []))

end

/-! ## Spectator geometry

The spectator costs ordinary width, but we will get a much better
rate at first order by using metric stability directly.
-/

/-- One family for the booth conclusions. -/
structure Family (f : Forge K) (C E : K) (u : ℝ) (G : K → Background K) : Prop where
  season (v) : f.Season C E (G v)
  drifts : Drifts G
  u0 : 0 ≤ u
  width : UniformZ u (Function.uncurry G)

lemma Family.cycle {u G} (F : Family f C E u G) : f.Cycle C E G :=
  ⟨F.season, u, F.width⟩

lemma single_family [GenericTheory] {u} (hg : f.Season C E g) (hu : 0 ≤ u)
    (hw : UniformZ u g) : Family f C E u (fun _ => g) where
  season _ := hg
  drifts v w x j _ a _ := by
    rw [sub_self, show (0 : Background K) = fun _ => 0 from rfl,
      iterZ_const_zero, size_zero]
    exact abs_nonneg _
  u0 := hu
  width := hw.pre_snd

lemma some_family [GenericTheory] (hg : f.Season C E g) :
    ∃ u, Family f C E u (fun _ => g) :=
  let ⟨u, h⟩ := hg.width
  ⟨max u 0, single_family hg (le_max_right ..) (h.mono' (le_max_left ..))⟩

def joint (f : Forge K) (i : Beam) (G : K → Background K)
    (p : K × Coord K) := f.lineAt i (G p.1) p.2

/-- Preliminary fee: line chart pre-clamping. -/
def entry (dw u : ℝ) := max (fee dw 627) (10^24 * u)

section
variable [SpoolTheory] {G : K → Background K} {u : ℝ}
  (F : Family f C E u G) (i : Beam)
include H F

lemma joint_lifts : LiftsOn (joint f i G) {p | f.runs p.2} :=
  ((H.usable i.copy i.south).lifts F.cycle).fst

lemma joint_hol (ha : f.runs a) (v : K) :
    Hol (joint f i G) (disc (entry dw u) (v,a)) := by
  have h := (H.usable i.copy i.south).width (v := v) F.cycle
    (show Room dw u (entry dw u) from ⟨F.u0, le_max_left .., le_max_right ..⟩)
    ha (fun t _ => F.width.hol _)
  let c := f.lineAt i (G v) a
  have hm : Hol (fun p => joint f i G p - c) (disc (entry dw u) (v,a)) :=
    FairZ.hol h |>.fst
  simpa only [sub_add_cancel] using hm.add (Hol.const c)

end

include H in
lemma move [GenericTheory] [SpoolTheory] (hg : f.Season C E g) (hg' : f.Season C E g')
    {e : K} (he : jump g g' e) (i : Beam) (ha : f.runs a) :
    size (f.lineAt i g a - f.lineAt i g' a) ≤ e / (f.d ^ s 612) :=
  let r := f.pass i.copy i.south g a - f.pass i.copy i.south g' a
  (size_fst_le r.1).trans <| (size_fst_le r).trans
    ((H.usable ..).move hg hg' ha (fun _ _ => he _))

section
variable [ArcTheory] [GenericTheory] [SpoolTheory]
  {G : K → Background K} {u : ℝ}
include H

/-- Uniform first-order bound up to the edges of `runs`. For
spectator increments, estimate a difference quotient directly by
the stability estimate. Only for increments within a snapshot use
the first-order bound from `Spool`. -/
lemma sharp (F : Family f C E u G) (i : Beam) {v w}
    (ha : f.runs a) (hw : size w ≤ 1) :
    size (difZ (joint f i G) (v,a) w) ≤ (f.d ^ s 612.1)⁻¹ := by
  have hh : HolAt (joint f i G) (v,a) := ⟨_, joint_hol H F i ha v⟩
  have hl := hol_line H (F.season v) i ha
  rcases w with ⟨s', b⟩
  have hs : |s'| ≤ 1 :=
    (size_k _).symm.trans_le ((size_fst_le (s',b)).trans hw)
  have hb : size b ≤ 1 := (size_snd_le (s',b)).trans hw
  have slice :
      difZ (joint f i G) (v,a) (0,b) = difZ (f.lineAt i (G v)) a b := by
    apply HasDifZ.difZ
    apply (hl.hasDifZ b).congr_line
    simp [joint]
  rw [show (s',b) = (s',0) + (0,b) by simp, hh.difZ_dir_add, slice]
  let d := difZ (joint f i G) (v,a) (s',0)
  obtain ⟨r, slope⟩ := hh.hasDifZ (s',0) 1
  let t := mon r
  let q := t⁻¹ • (f.lineAt i (G (v+t*s')) a - f.lineAt i (G v) a)
  have ht : 0 < t := mon_pos r
  have est : size q ≤ (f.d ^ s 612)⁻¹ := by
    unfold q
    rw [size_smul, abs_of_pos (inv_pos.mpr ht), inv_mul_le_iff₀ ht, ← div_eq_mul_inv]
    refine le_trans (move H (F.season _) (F.season _) (F.drifts _ _) i ha)
      (div_le_div_of_nonneg_right ?_ (pos H _).le)
    rw [add_sub_cancel_left, abs_mul, abs_of_pos ht]
    exact mul_le_of_le_one_right ht.le hs
  have err : size (d-q) ≤ 1 := by
    have hm := slope t (Price.mon r) ht.ne'
    rw [show (v,a) + t • (s', (0 : Coord K)) = (v + t*s', a) by simp] at hm
    change Price 1 (q-d) at hm
    rw [size_sub_rev, ← mon_zero]
    exact (le_abs_self _).trans
      (high_size.mpr (hm.high zero_lt_one)).abs_lt_mon.le
  have spec := (size_le_size_sub_add d q).trans (add_le_add err est)
  exact (size_add_le d _).trans
    ((add_le_add spec (dif_size H (F.season v) i ha hb)).trans (by ksolve (dial := dial H) []))

end

/-! ## Meridian stability -/

variable {x y : K4}

/-- Coarse range of radius. -/
def Strip (x : K4) : Prop := srad x ∈ Icc 1 4

omit [Request] [Design] [Block] in
lemma Strip.pos (hx : Strip x) : 0 < srad x := zero_lt_one.trans_le hx.1

section
include H

private lemma tiny :
    0 < f.m ^ 1957 ∧ f.m ^ 1957 ≤ f.m ^ 1956 ∧
    f.d ^ s 401 ≤ f.m ^ 1956 ∧ f.S ∈ Icc (f.d ^ s 401) 1 := by
  obtain ⟨e,hp,hq,h,hd,hm,hS⟩ := H.dial
  let D : KSolve.Dial f.d e := ⟨h,hq,hp,hd.symm,H.d_le⟩
  have sub (p q) : e (p-q) = e p / e q := by
    rw [eq_div_iff (hq q).ne', ← h, sub_add_cancel]
  rw [hm, hS, sub]
  rodprobe D

private lemma bandS : f.S ∈ Icc (f.d ^ s 401) 1 := (tiny H).2.2.2

private lemma posS : 0 < f.S := (pos H _).trans_le (bandS H).1

private lemma radius (x : K4) :
    srad x = 3 + (f.meridian x).2 * f.S :=
  (by simp [meridian, Round.R, (posS H).ne'])

end

section
variable [AxK.Theory]
omit [Request] [Design] [Block] in
private lemma Strip.rad (hx : Strip x) : HolAt srad x :=
  let ⟨p,hp⟩ := exists_low hx.pos.ne'
  ⟨p, hol_srad hp⟩

variable [ArcTheory]
include H

private lemma mer_hol (hx : Strip x) : HolAt f.meridian x :=
  ((HolAt.id.apply 3).div hx.rad hx.pos.ne').pair
    ((hx.rad.sub (.const 3)).div (.const _) (posS H).ne')

private lemma mer_dif (hx : Strip x) (v : K4) :
    difZ f.meridian x v =
      ((v 3 * srad x - x 3 * (dr x ⬝ᵥ v)) / srad x ^ 2, (dr x ⬝ᵥ v) / f.S) := by
  apply HasDifZ.difZ
  have h := hx.rad.hasDifZ v
  rw [difZ_srad hx.pos] at h
  refine ((HasDifZ.id.apply 3).div h hx.pos.ne').pair ?_
  have q := (h.sub (.const 3)).div (.const _) (posS H).ne'
  rw [sub_zero, mul_zero, sub_zero, sq, mul_div_mul_right _ _ (posS H).ne'] at q
  exact q

private lemma fold_hol (hx : Strip (sided i.south x)) : HolAt (f.folds i) x :=
  (mer_hol H hx).comp (side_hol _ _)

private lemma fold_dif (hx : Strip (sided i.south x)) (v : K4) :
    difZ (f.folds i) x v = difZ f.meridian (sided i.south x) (sided i.south v) := by
  unfold folds
  rw [(mer_hol H hx).difZ_comp (side_hol _ _), side_dif]

end

section
variable [GenericTheory]

omit [Request] [Design] [Block] [GenericTheory] in
private lemma axial (x : K4) : |x 3| ≤ srad x := Compass.coord x 2

omit [Request] [Design] [Block] in
private lemma axial_gap (x y : K4) : |x 3 - y 3| ≤ size (x-y) :=
  abs_apply_le_size (x-y) 3

include H

/-- The meridian folding, stable in position. -/
private lemma mer_near (hx : Strip x) (hy : Strip y)
    (hxy : size (x-y) ≤ f.d ^ s 648) :
    size (f.meridian x - f.meridian y) ≤ f.d ^ s 647 := by
  unfold meridian lat Round.R
  rodprobe (dial H) [bandS H, hx, hy, Compass.srad_lip x y, axial x, axial y,
    axial_gap x y, hxy]

variable [AxK.Theory] [ArcTheory]

private lemma mer_dif_size (hx : Strip x) {v : K4} (hv : size v ≤ (f.d ^ s 614)⁻¹) :
    size (difZ f.meridian x v) ≤ (f.d ^ s 615)⁻¹ := by
  rw [mer_dif H hx]
  rodprobe (dial H) [bandS H, hx, hv, axial x, abs_apply_le_size v 3, Compass.dr_size x]

private lemma mer_dif_near (hx : Strip x) (hy : Strip y)
    (hxy : size (x-y) ≤ f.d ^ s 648)
    {v w : K4} (hv : size v ≤ (f.d ^ s 614)⁻¹) (hw : size w ≤ (f.d ^ s 614)⁻¹)
    (hvw : size (v-w) ≤ f.d ^ s 647.9) :
    size (difZ f.meridian x v - difZ f.meridian y w) ≤ f.d ^ s 647.8 := by
  rw [mer_dif H hx, mer_dif H hy]
  rodprobe (dial H) [bandS H, hx, hy, Compass.srad_lip x y, axial x, axial y,
    axial_gap x y, hxy, hv, hw, hvw, abs_apply_le_size v 3, abs_apply_le_size w 3,
    axial_gap v w, Compass.dr_lip hx.1 hy.pos.ne', Compass.dr_size x, Compass.dr_size y]

end

/-! ## Following the core -/

section
variable (i : Beam)
include H

private lemma mer_chart (ha : f.runs a) :
    f.meridian (f.chart i.copy a) = f.lineSpot i.copy (a.1 2) a.2 :=
  let h := of_eventually_nhdsZ (trajectory H i ha).merid
  h

/-- A convenient reference sector. -/
private lemma sector (ha : f.runs a) :
    let x := f.chart i.copy a
    srad x ∈ Icc 3 3.1 ∧ lat x ∈ Icc (f.m^1956) 0.997 := by
  intro x
  have hh : f.meridian x = _ := mer_chart H i ha
  have hz : (f.meridian x).2 ∈ Icc 0.00499 0.05012 := hh.symm ▸ (needle H i ha).r_range
  constructor
  · rw [radius H]
    constructor <;> ksolve [posS H, (bandS H).2, hz.1, hz.2]
  · change (f.meridian x).1 ∈ _
    rw [hh]
    exact (needle H i ha).y_range

private lemma zenith (ha : f.runs a) :
    3 * f.m ^ 1956 ≤ f.chart i.copy a 3 := by
  obtain ⟨h,k⟩ := sector H i ha
  rw [lat] at k
  refine le_trans ?_ ((le_div_iff₀ (by ksolve [h.1])).mp k.1)
  rw [mul_comm 3]
  exact mul_le_mul_of_nonneg_left h.1 ((tiny H).1.le.trans (tiny H).2.1)

private lemma strip_chart (ha : f.runs a) : Strip (f.chart i.copy a) := by
  rodprobe +scalar (dial H) [(sector H i ha).1]

end

section
variable [AxK.Theory] [GenericTheory] [SpoolTheory]
  (hg : f.Season C E g) (i : Beam)
include H hg

private lemma strip_line (ha : f.runs a) :
    Strip (sided i.south (f.lineAt i g a)) := by
  have gap := le_trans (Compass.srad_lip ..)
    (mul_le_mul_of_nonneg_left (by_core H hg i ha) (by norm_num))
  constructor <;> ksolve (dial := dial H) [gap, (sector H i ha).1.1, (sector H i ha).1.2]

lemma side (ha : f.runs a) :
    f.m ^ 1957 ≤ sided i.south (f.lineAt i g a) 3 := by
  ksolve (dial := dial H) [(tiny H).2.1, (tiny H).2.2.1, zenith H i ha,
    (axial_gap ..).trans (by_core H hg i ha)]

private lemma follows (ha : f.runs a) :
    size (f.folds i (f.lineAt i g a) - f.lineSpot i.copy (a.1 2) a.2) ≤ f.d ^ s 647 := by
  rw [← mer_chart H i ha]
  exact mer_near H (strip_line H hg i ha) (strip_chart H i ha) (by_core H hg i ha)

end

omit [Request] [Design] [Block] in
private lemma hemisphere {s t : Bool} (hs : 0 < sided s x 3) (ht : 0 < sided t x 3) : s = t := by
  cases s <;> cases t
  · rfl
  · exact (not_lt_of_ge (neg_nonpos.mpr hs.le) ht).elim
  · exact (not_lt_of_ge (neg_nonpos.mpr ht.le) hs).elim
  · rfl

include H in
lemma compare [AxK.Theory] [GenericTheory] [SpoolTheory] {j : Beam}
    (hg : f.Season C E g) (hg' : f.Season C E g')
    (ha : f.reads i g x a) (hb : f.reads j g' x b) :
    i.south = j.south ∧ f.Skew i.copy j.copy (a.1 2) (b.1 2) a.2 b.2 := by
  have e := hemisphere (x := x) (ha.2 ▸ (tiny H).1.trans_le (side H hg i ha.1))
    (hb.2 ▸ (tiny H).1.trans_le (side H hg' j hb.1))
  refine ⟨e, H.skew (run_range H ha.1) (run_span H ha.1)
    (run_range H hb.1) (run_span H hb.1) ?_⟩
  have A := follows H hg i ha.1
  have B := follows H hg' j hb.1
  rw [ha.2, folds, e] at A
  rw [hb.2, folds] at B
  have sum := le_trans (size_sub_le ..) (add_le_add B A)
  rw [sub_sub_sub_cancel_left] at sum
  exact sum.trans (by ksolve (dial := dial H) [])

/-! ## Folded differential -/

/-- Prediction in reference coordinates. -/
def prospect (f : Forge K) (i : Beam) (a w : Coord K) : Spot K :=
  w.1 2 • f.lineDir i.copy (a.1 2) a.2 + w.2 • f.lineVel i.copy (a.1 2) a.2

private lemma prospect_vel (f : Forge K) (i : Beam) (a) :
    prospect f i a (0,1) = f.lineVel i.copy (a.1 2) a.2 := by
  simp [prospect]

section
variable [ArcTheory] (i : Beam)
include H

private lemma predict (ha : f.runs a) (w : Coord K) :
    HasDifZ (fun b : Coord K => f.lineSpot i.copy (b.1 2) b.2)
      a w (prospect f i a w) := by
  let x := a.1 2
  let t := a.2
  let F := Function.uncurry (f.lineSpot i.copy)
  have N := needle H i ha
  have hz : HolAt F (x,t) := N.hol
  have lab : f.lineDir i.copy x t = difZ F (x,t) (1,0) :=
    ((HasDifZ.id (x := x) (v := 1)).pair (.const t) |>.comp hz).difZ
  have vel : f.lineVel i.copy x t = difZ F (x,t) (0,1) := by
    have hw := (N.hol_Y.hasDifZ 1).pair (N.hol_R.hasDifZ 1)
    exact hw.difZ.symm.trans
      ((HasDifZ.const x).pair (.id (x := t) (v := 1)) |>.comp hz).difZ
  rw [prospect, lab, vel, ← hz.difZ_dir_smul, ← hz.difZ_dir_smul, ← hz.difZ_dir_add,
    show w.1 2 • ((1,0) : K × K) + w.2 • (0,1) = (w.1 2, w.2) by simp]
  have id := HasDifZ.id (x := a) (v := w)
  exact ((id.fst.apply 2).pair id.snd).comp (g := F) hz

variable [AxK.Theory] [GenericTheory] [SpoolTheory]

/-- The meridian differential has an exact factorization on reference
shots. -/
private lemma ideal (ha : f.runs a) (w : Coord K) :
    difZ (f.folds i) (f.lineAt i f.g a) (difZ (f.lineAt i f.g) a w) =
      prospect f i a w := by
  have ha' := fold_hol H (i := i) (strip_line H (base H) i ha)
  rw [← ha'.difZ_comp (hol_line H (base H) i ha)]
  apply HasDifZ.difZ
  apply (predict H i ha w).congr
  filter_upwards [around_core H (i := i) ha, (trajectory H i ha).merid] with b h k
  rw [folds, h, k]

end

section
variable [ArcTheory] [GenericTheory] [SpoolTheory] (hg : f.Season C E g) (i : Beam)
include H hg

private lemma mid (ha : f.runs a) {w} (hw : size w ≤ (f.d ^ s 613.1)⁻¹) :
    size (sided i.south (difZ (f.lineAt i g) a w)) ≤ (f.d ^ s 614)⁻¹ := by
  rw [side_size]
  exact (stretch_dif (hol_line H hg i ha) (fun _ => dif_size H hg i ha) w).trans
    (by ksolve (dial := dial H) [hw, size_nonneg w])

private lemma mid_gap (ha : f.runs a) (w) :
    size (difZ (f.lineAt i g) a w - difZ (f.lineAt i f.g) a w) ≤ size w * f.d ^ s 648 := by
  obtain ⟨u, hu, e⟩ := normalize w
  conv_lhs => rw [← e]
  rw [(hol_line H hg i ha).difZ_dir_smul, (hol_line H (base H) i ha).difZ_dir_smul,
    ← smul_sub, size_smul, abs_of_nonneg (size_nonneg _)]
  exact mul_le_mul_of_nonneg_left (dif_near H hg i ha hu) (size_nonneg w)

variable [AxK.Theory]

/-- The factorization is stable in the actual shots, even when tested
on the image of a unit vector by the inverse chart differential. -/
private lemma threshold (ha : f.runs a) {w} (hw : size w ≤ (f.d ^ s 613.1)⁻¹) :
    size (difZ (f.folds i) (f.lineAt i g a) (difZ (f.lineAt i g) a w) -
      prospect f i a w) ≤ f.d ^ s 647.8 := by
  have hx := strip_line H hg i ha
  have hy := strip_line H (base H) i ha
  rw [← ideal H i ha, fold_dif H hx, fold_dif H hy]
  refine mer_dif_near H hx hy ?_ (mid H hg i ha hw) (mid H (base H) i ha hw) ?_
  · rw [side_diff]; exact by_base H hg i ha
  · rw [side_diff]
    exact (mid_gap H hg i ha w).trans (by ksolve (dial := dial H) [hw])

omit hg [AxK.Theory] [ArcTheory] [SpoolTheory] in
private lemma small_time :
    size ((0,1) : Coord K) ≤ (f.d ^ s 613.1)⁻¹ := by
  rodprobe (dial H)

omit hg in
private lemma vel_size (ha : f.runs a) :
    size (f.lineVel i.copy (a.1 2) a.2) ≤ (f.d ^ s 615)⁻¹ := by
  have hx := strip_line H (base H) i ha
  rw [← prospect_vel (i := i) (a := a), ← ideal H i ha, fold_dif H hx]
  exact mer_dif_size H hx (mid H (base H) i ha (small_time H))

lemma merid (ha : f.runs a) :
    HolAt (f.folds i) (f.lineAt i g a) ∧
    size (f.folds i (f.lineAt i g a) - f.lineSpot i.copy (a.1 2) a.2) ≤ f.d ^ s 647 ∧
    size (difZ (f.folds i) (f.lineAt i g a) (f.lineVelAt i g a) -
      f.lineVel i.copy (a.1 2) a.2) ≤ f.d ^ s 647 := by
  refine ⟨fold_hol H (strip_line H hg i ha), follows H hg i ha, ?_⟩
  rw [← dif_time H hg i ha, ← prospect_vel (i := i) (a := a)]
  exact (threshold H hg i ha (small_time H)).trans (by ksolve (dial := dial H) [])

end

include H in
private lemma cross_est [GenericTheory] {v d h : Spot K} {k t : K}
    (hv : size v ≤ (f.d ^ s 615)⁻¹)
    (e : size (h - (k • d + t • v)) ≤ f.d ^ s 647.8) :
    |cross v d * k - cross v h| ≤ f.d ^ s 647 := by
  rw [abs_sub_comm,
    show cross v h - cross v d * k = cross v (h - (k • d + t • v)) from by
      simp [cross]; ring]
  generalize h - (k • d + t • v) = w at e ⊢
  unfold cross
  rodprobe (dial H) [hv, e]

include H in
/-- Label conormal. In the reference picture the label is detected by
the area functional, which kills the ruling velocity. Apply stability
working on a chart preimage of the test vector: only first derivatives
are needed and the latch tests exactly there. -/
lemma orient [ArcTheory] [GenericTheory] [SpoolTheory] [AxK.Theory]
    (hg : f.Season C E g) (ha : f.reads i g x a)
    {v : K4} (hv : size v ≤ 100) :
    |cross (f.lineVel i.copy (a.1 2) a.2) (f.lineDir i.copy (a.1 2) a.2)
      * (f.latch i g a ⬝ᵥ v) -
      cross (f.lineVel i.copy (a.1 2) a.2) (difZ (f.folds i) x v)| ≤ f.d ^ s 647 := by
  let w := unpack ((jac f i g a)⁻¹ *ᵥ v)
  have hw : size w ≤ (f.d ^ s 613.1)⁻¹ :=
    (unpack_size _).trans (by rodprobe (dial H) [jac_inv H hg i ha.1, hv])
  rw [← ha.2, ← jac_back H hg i ha.1 v, latch H hg i ha.1]
  exact cross_est H (vel_size H i ha.1) (threshold H hg i ha.1 hw)

/-! ## Entry from the meridian

On the reference side two labels are still free at the chosen
transverse label (and affine time). They realize arbitrary time
and longitude. Our reference sector stays clear of the axis, so
close in meridian coordinates is close in space once those two
are aligned.
-/

section
omit [Request] [Design] [Block]
variable [AxK.Theory]

private lemma around_axis (hx : Strip x) (h : |lat x| ≤ 0.998) :
    cylrad x ∈ Icc 0.04 4 := by
  refine ⟨?_, (cylrad_le _).trans hx.2⟩
  rw [lat, abs_div, abs_of_pos hx.pos, div_le_iff₀ hx.pos] at h
  have q : (x 3)^2 ≤ (0.998 * srad x)^2 := by
    rw [← sq_abs (x 3)]
    exact pow_le_pow_left₀ (abs_nonneg _) h _
  have k : (0.04 : K)^2 ≤ cylrad x ^ 2 := by
    ksolve [q, srad_sq' x, one_le_pow₀ hx.1 (n := 2)]
  exact le_of_sq_le_sq k (cylrad_nonneg _)

/-- Coordinates on a circle orbit in polar form. -/
private lemma orbit {q : K4} (hq : q ∈ polarDom) :
    polar q =
      let r := cylrad (polar q)
      vec4 (q 0) (r * K.cos (q 1)) (r * K.sin (q 1)) (polar q 3) := by
  dsimp only
  rw [cylrad_polar hq, polar_eq, ← mul_assoc, ← mul_assoc (q 2) _ (K.sin _)]
  rfl

private lemma circle_pair (hx : 0 < cylrad x) (hy : 0 < cylrad y) :
    ∃ T z l, shiftT T (AxK.rot z x) =
        vec4 (y 0) (cylrad x * K.cos l) (cylrad x * K.sin l) (x 3) ∧
      y = vec4 (y 0) (cylrad y * K.cos l) (cylrad y * K.sin l) (y 3) := by
  obtain ⟨p, hp, rfl⟩ := exists_polar hx
  obtain ⟨q, hq, rfl⟩ := exists_polar hy
  rw [polar_zero q]
  let z := q 1 - p 1
  let T := q 0 - p 0
  refine ⟨T, z, q 1, ?_, orbit hq⟩
  let b := shiftT T (AxK.shiftZ z p)
  have eb : polar b = shiftT T (AxK.rot z (polar p)) := by
    unfold b; rw [polar_shiftT, polar_shiftZ]
  have hb : b ∈ polarDom :=
    (polarDom_shiftT _).mpr ((polarDom_shiftZ _).mpr hp)
  have b0 : b 0 = q 0 := add_sub_cancel _ _
  have b1 : b 1 = q 1 := add_sub_cancel _ _
  apply eb.symm.trans
  refine (orbit hb).trans ?_
  dsimp only
  rw [eb, cylrad_shiftT, cylrad_rot, b0, b1]
  rfl

omit [AxK.Theory] in
private lemma angle_bound {r s k d : K} (hr : |r-s| ≤ d) (hk : |k| ≤ 1) :
    |r*k - s*k| ≤ d := by
  rw [← sub_mul, abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _) hk).trans hr

private lemma rotate [GenericTheory] (hx : 0 < cylrad x) (hy : 0 < cylrad y)
    {e : K} (h : |x 3 - y 3| ≤ e) (h' : |cylrad x - cylrad y| ≤ e) :
    ∃ T z, size (shiftT T (AxK.rot z x) - y) ≤ e := by
  obtain ⟨T,z,l,hx,hy⟩ := circle_pair hx hy
  refine ⟨T,z, ?_⟩
  rw [hy, hx]
  refine size_vector_le_iff.mpr fun j => ?_
  fin_cases j
  · change |y 0 - y 0| ≤ e
    rw [sub_self, abs_zero]
    exact (abs_nonneg _).trans h
  · exact angle_bound h' (K.abs_cos_le_one l)
  · exact angle_bound h' (K.abs_sin_le_one l)
  · exact h

end

section
variable [AxK.Theory] [GenericTheory]
include H

private lemma align (hx : srad x ∈ Icc 3 3.1) (kx : |lat x| ≤ 0.997)
    (h : size (f.meridian x - f.meridian y) ≤ f.d ^ s 619) :
    ∃ T z, size (shiftT T (AxK.rot z x) - y) ≤ f.d ^ s 618.8 := by
  let r := f.meridian x - f.meridian y
  have ang : |lat x - lat y| ≤ f.d ^ s 619 :=
    (size_k _).symm.trans_le ((size_fst_le r).trans h)
  have rad : |srad x - srad y| ≤ f.d ^ s 619 := by
    rw [radius H x, radius H y, add_sub_add_left_eq_sub, ← sub_mul, abs_mul, abs_of_pos (posS H)]
    refine (mul_le_of_le_one_right (abs_nonneg _) (bandS H).2).trans ?_
    exact (size_k _).symm.trans_le ((size_snd_le r).trans h)
  have sx : Strip x := by rodprobe +scalar (dial H) [hx]
  have sy : Strip y := by constructor <;> ksolve (dial := dial H) [hx.1, hx.2, rad]
  have ky : |lat y| ≤ 0.998 := by ksolve (dial := dial H) [ang, kx]
  have cx := around_axis sx (kx.trans (by norm_num))
  have cy := around_axis sy ky
  have ax : |x 3 - y 3| ≤ f.d ^ s 618.9 := by
    suffices |lat x * srad x - lat y * srad y| ≤ f.d ^ s 618.9 by
      rwa [lat, lat, div_mul_cancel₀ _ sx.pos.ne', div_mul_cancel₀ _ sy.pos.ne'] at this
    rodprobe +scalar (dial H) [ang, rad, sx, sy, kx, ky]
  refine rotate (by ksolve [cx.1]) (by ksolve [cy.1]) (ax.trans (by rodprobe (dial H))) ?_
  rw [show cylrad x - cylrad y =
      ((srad x ^ 2 - x 3 ^ 2) - (srad y ^ 2 - y 3 ^ 2)) / (cylrad x + cylrad y) by
    rw [eq_div_iff (by ksolve [cx.1, cy.1]), srad_sq' x, srad_sq' y]; ring]
  rodprobe +scalar (dial H) [rad, ax, sx, sy, axial x, axial y, cx, cy]

end

private lemma dial_wall [AxK.Theory] (k : Copy) (x t T z : K) :
    f.chart k (![T,z,x],t) =
      shiftT T (AxK.rot z (f.chart k (![0,0,x],t))) := by
  let v := (f.ray (f.bend k x) t).1
  unfold chart
  change shiftT (T - f.lag k x) (AxK.rot z v) =
    shiftT T (AxK.rot z (shiftT (0 - f.lag k x) (AxK.rot 0 v)))
  rw [rot_zero, rot_shiftT, ← shiftT_add, ← add_sub_assoc, add_zero]

include H in
lemma enter [AxK.Theory] [GenericTheory] [SpoolTheory]
    (hg : f.Season C E g) (P : f.Plain i g)
    {x t : K} (ha : f.apron (![0,0,x],t))
    (h : size (f.lineSpot i.copy x t - f.folds i y) ≤ f.d^s 619) :
    ∃ b, f.reads i g y b ∧ |b.2 - t| + |b.1 2 - x| ≤ f.d^s 618 := by
  obtain ⟨hx,kx⟩ := sector H i (apron_runs H ha)
  obtain ⟨T,z,r⟩ := align H (y := sided i.south y) hx
    (by ksolve [kx.1, kx.2, (tiny H).1.trans_le (tiny H).2.1])
    (by rw [mer_chart H i (apron_runs H ha)]; exact h)
  rw [← dial_wall] at r
  let a : Coord K := (![T,z,x],t)
  have pa : f.apron a := ha
  have gap : size (y - f.lineAt i g a) ≤ f.d ^ s 618.7 := by
    rw [size_sub_rev, ← side_diff i.south]
    have m := (size_add_le ..).trans (add_le_add (by_core H hg i (apron_runs H pa)) r)
    rw [sub_add_sub_cancel] at m
    exact m.trans (by rodprobe (dial H))
  obtain ⟨b,hb,k⟩ := P.onto pa (gap.trans (by rodprobe (dial H)))
  rw [size_sub_rev a] at k
  refine ⟨b,hb, le_trans (add_le_add ((time_gap b a).trans k) ((launch_gap b a 2).trans k)) ?_⟩
  ksolve (dial := dial H) [gap]

/-! ## Inverse chart -/

/-- Static inverse-chart geometry. -/
structure Grain (f : Forge K) (C E : K) : Prop where
  close {g : _} {i : _} {x : _} {y : _} {a : _} {b : _} : f.Season C E g →
    f.reads i g x a → f.reads i g y b → |a.1 1 - b.1 1| ≤ 4 →
    size (a - b) ≤ size (x-y) / f.d^s 615.1
  unique {g : _} {i : _} {x : _} {a : _} {b : _} : f.Season C E g →
    f.reads i g x a → f.reads i g x b →
    ∃ z, loop z ∧ b = a + Forge.rot z
  onto {g : _} {i : _} {a : _} {y : _} : f.Season C E g →
    f.apron a → size (y - f.lineAt i g a) ≤ f.d^s 618 →
    ∃ b, f.reads i g y b ∧ size (a - b) ≤ size (y - f.lineAt i g a) / f.d^s 615.1

section
variable [GenericTheory] [ArcTheory] [IntegrationTheory] [SpoolTheory]
include H
section
variable (hg : f.Season C E g)
include hg

/-- Stability between core and actual metric, in Lipschitz seminorm
on the full label cylinder. -/
private lemma deformation (i : Beam) (ha : f.runs a) (hb : f.runs b) :
    size ((f.lineAt i g a - f.lineAt i f.g a) - (f.lineAt i g b - f.lineAt i f.g b))
      ≤ size (a-b) * f.d ^ s 648 := by
  apply Opens.segment ((lifts_line H hg i).sub (lifts_line H (base H) i))
    (run_chord hb ha) (mul_nonneg (size_nonneg _) (pos H _).le)
  intro c hc
  exact ⟨_, ((hol_line H hg i hc).hasDifZ _).sub ((hol_line H (base H) i hc).hasDifZ _),
    mid_gap H hg i hc _⟩

variable [AxK.Theory]

private lemma close (ha : f.reads i g x a) (hb : f.reads i g y b)
    (h : |a.1 1 - b.1 1| ≤ 4) :
    size (a-b) ≤ size (x-y) / f.d ^ s 615.1 := by
  have core := H.close_chart (k := i.copy)
    (run_range H ha.1) (run_span H ha.1) (run_range H hb.1) (run_span H hb.1) h
  rw [← at_core H (i := i) ha.1, ← at_core H (i := i) hb.1, side_diff] at core
  have move := deformation H hg i ha.1 hb.1
  rw [ha.2, hb.2, sub_sub_sub_comm, size_sub_rev] at move
  have gap := (size_le_size_sub_add ..).trans (add_le_add_left move _)
  ksolve (dial := dial H) [core, gap, size_nonneg (a-b)]

private lemma unique (ha : f.reads i g x a) (hb : f.reads i g x b) :
    ∃ z, loop z ∧ b = a + Forge.rot z := by
  obtain ⟨z,hz,h⟩ := reduce (a.1 1) (b.1 1)
  have k := close H hg (shift H hg ha hz) hb (h.trans (by ksolve [pi_hi]))
  rw [sub_self, size_zero, zero_div] at k
  exact ⟨z, hz, (sub_eq_zero.mp (size_eq_zero.mp (k.antisymm (size_nonneg _)))).symm⟩

private lemma onto (ha : f.apron a) (hy : size (y - f.lineAt i g a) ≤ f.d ^ s 618) :
    ∃ b, f.reads i g y b ∧ size (a - b) ≤ size (y - f.lineAt i g a) / f.d ^ s 615.1 := by
  have small : 2*(f.d ^ s 615.1)⁻¹*size (y - f.lineAt i g a) < f.d ^ s 617.7 := by
    ksolve (dial := dial H) [hy]
  have dim : Module.finrank K (Coord K) = Module.finrank K K4 := by
    simp [Coord, Launch, K4]
  obtain ⟨b,hb,k⟩ := ZoomCalc.open_ball dim (inv_pos.mpr (pos H _))
    ((lifts_line H hg i).mono (fun _ => run_ball H ha))
    (fun _ h => hol_line H hg i (run_ball H ha h.le)) (by
      intro b c kb kc
      rw [← div_eq_inv_mul]
      exact close H hg ⟨run_ball H ha kb,rfl⟩ ⟨run_ball H ha kc,rfl⟩
        (by ksolve (dial := dial H) [launch_gap b a 1, launch_gap c a 1, kb, kc]))
    y small
  refine ⟨b, ⟨run_ball H ha (k.trans ?_),hb⟩, ?_⟩
  · ksolve (dial := dial H) [hy]
  · rwa [size_sub_rev, div_eq_inv_mul]

end

lemma grain [AxK.Theory] : Grain f C E where
  close hg := close H hg
  unique hg := unique H hg
  onto hg := onto H hg

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Arch.Canvas
