module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Kin.Motion

/-!
# Preparing forces

Constructor for `ForceTheory`. The violation of compatibility after
cutoff is confined to the transition region; in inner units identify
it with the pointwise cutoff defect. Repair by the cabin operator.
We also track this construction along paths with moving frames.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Kin

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

section

open ZoomCalc Wave Wave.Lab Ext Filter
open scoped Matrix

variable [Request] [Design] [Block] [Loom]

/- Uniform implementation sections with full contract context. -/

set_option linter.unusedSectionVars false

open Cal Ext.EE.Spot Surf AxK
open Bridge hiding srad
open Kiosk

variable [GenericTheory] [ElemTheory] [ArcTheory] [KmanTheory] [Cal.ZoomTheory]
  [AxK.Theory] [WAction.Skin.Theory] [IntegrationTheory] [KBridgeTheory]
  [TorusAPI.SpaceTheory] [TorusAPI.HaarTheory]
  [LinearTheory] [EE.Theory] [WAction.Theory] [ADS.Collar.Theory]
  [AFTheory] [SS.ToolsTheory] [WidthTheory] [KShellTheory]
  [Feedback] [RelayTheory]
variable [DetuneTheory]

open CabinDR Logbook Motion

namespace Prepayment
open Matrix

variable {N : Panel} {σ : Speed} {Q : Frame} {b : Burden} {ζ : K → K} {f : LabTen}
variable {x y : KV 4}

lemma fee (hw : N.q.Worthy) : rim N 5 < 1 := (rim_lt hw (by norm_num)).trans room

lemma cmp (N : Panel) {u v : K} (l : u ≤ v) : edge N u ≤ edge N v :=
  add_le_add le_rfl (mul_le_mul_of_nonneg_right l (mon_pos _).le)

lemma dist_sub (N) : district N ⊆ band := rim_sub N (by norm_num)

def gauge (x : KV 4) := 2 * srad x / ftn

lemma gauge_le (N x u) : gauge x ≤ edge N u ↔ srad x ≤ rim N u := by
  rw [gauge, rim_eq, div_le_iff₀ pos, le_div_iff₀ two_pos, mul_comm 2]

lemma le_gauge (N x u) : edge N u ≤ gauge x ↔ rim N u ≤ srad x := by
  rw [gauge, rim_eq, le_div_iff₀ pos, div_le_iff₀ two_pos, mul_comm 2]

lemma gauge_lab (q : Seated Q) (y) : gauge (toLab ftn Q y) = srad y := by
  rw [gauge, q.lab_srad]
  field_simp [pos.ne']

lemma near_scalar {r d : K} (h : 0 < d) :
    ∀ᶠ z in nhdsZ r, |z-r| < d := by
  obtain ⟨p, k⟩ := exists_low h.ne'
  filter_upwards [disc_mem_nhdsZ p] with z hz
  exact (mem_disc.mp hz).abs_lt k |>.trans_eq (abs_of_pos h)

variable (c : Curtain N ζ)
include c

lemma high_deriv {r : K} (h : edge N 5.8 ≤ r) : difZ ζ r 1 = 0 := by
  obtain ⟨p, s⟩ := c.smooth
  have k : Hol ζ (disc p r) := s.hol _ trivial
  let z := r+mon (p+1)
  have d : z ∈ disc p r := by
    rw [mem_disc, show z = _ by rfl, add_sub_cancel_left]
    zprice []
  have l : r < z := lt_add_of_pos_right _ (mon_pos _)
  have e : ζ =ᶠ[nhdsZ z] fun _ => 1 :=
    (near_scalar (sub_pos.mpr l)).mono fun _ a =>
      c.high _ (h.trans (by linarith only [(abs_lt.mp a).1]))
  have m := (k.center d).eqOn_disc_of_eventuallyEq (.const _) e
  rw [disc_eq d] at m
  exact ((HasDifZ.const _).congr ((disc_mem_nhdsZ p).mono (fun _ a => (m a).symm))).difZ

lemma low_deriv {r : K} (h : r ≤ edge N 5) : difZ ζ r 1 = 0 := by
  have l : r < edge N 5.1 := h.trans_lt (by
    unfold edge; gcongr
    · exact mon_pos _
    · norm_num)
  exact ((HasDifZ.const _).congr ((near_scalar (sub_pos.mpr l)).mono fun _ a =>
    (c.low _ (by change _ ≤ edge _ _; linarith only [(abs_lt.mp a).2])).symm)).difZ

omit c

/-! ## On the lab side -/

abbrev product (u : Set (KV 4)) := (Set.univ : Set Phase) ×ˢ u

/-- Extend smoothness of a cutoff tensor to the left. -/
lemma earlier {r t : K} (h : SmoothZ (Function.uncurry f) (product (shell r 1)))
    (l : r < t) (z : ∀ θ x, srad x ≤ t → f θ x = 0) :
    SmoothZ (Function.uncurry f) (product band) := by
  obtain ⟨u, k, j⟩ := exists_between l
  obtain ⟨p, h⟩ := h
  obtain ⟨q, a⟩ := exists_low (sub_pos.mpr k).ne'
  let w := max p q
  have m {x y : Phase × KV 4} (d : y ∈ kBall w x) : srad y.2 - srad x.2 < u - r := by
    rw [kBall_prod] at d
    exact (le_abs_self _).trans_lt (lt_of_lt_of_eq (((high_rad d.2).mono (le_max_right ..)).abs_lt a)
      (abs_of_pos (sub_pos.mpr k)))
  have zone {x} (hx : x ∈ product band) (hu : r ≤ srad x.2) :
      x ∈ product (shell r 1) :=
    ⟨hx.1, shell_iff.mpr ⟨hu, (shell_iff.mp hx.2).2⟩⟩
  refine ⟨w, ?_, ?_⟩
  · have o : LiftsOn (fun x => srad x.2) (kThick w (product band)) :=
      lifts_rad.comp LiftsOn.id.snd (fun _ _ => trivial)
    refine LiftsOn.glue₂ (.lt (.const u) o) (.lt o (.const t))
      (fun x _ => (lt_or_ge u (srad x.2)).imp id (fun b => b.trans_lt j)) ?_ ?_
    · apply h.lifts.mono
      rintro y ⟨⟨x, hx, d⟩, hu⟩
      exact ⟨x, zone hx (by linarith only [m d, hu]), kBall_anti (le_max_left ..) d⟩
    · exact (LiftsOn.const 0).congr fun _ b => (z _ _ b.2.le).symm
  intro x hx
  rcases le_total r (srad x.2) with s|s
  · exact (h.hol _ (zone hx s)).mono (kBall_anti (le_max_left ..))
  · exact (Hol.const 0).congr fun _ d => (z _ _ (by linarith only [m d, s, j])).symm

def film (ζ : K → K) (v : KV 3) := ζ (2 * krad v / ftn)
def mask (ζ : K → K) x := film ζ (ksp x)

lemma mask_eq (ζ x) : mask ζ x = ζ (gauge x) := by rw [gauge, Bridge.srad]; rfl

lemma crop_eq (ζ f θ x) : crop ζ f θ x = mask ζ x • f θ x := rfl

lemma mask_at (ζ t v) : mask ζ (ktx t v) = film ζ v := by rw [mask, ksp_ktx]

lemma film_neg (ζ v) : film ζ (-v) = film ζ v := by rw [film, krad_neg];rfl

include c

lemma film_smooth : SmoothZ (film ζ) (belt gate 1) := by
  have k := belt_compact (b := 1) gate_nn
  have h : SmoothZ (fun x => x ⬝ᵥ x) (belt gate 1) :=
    .sum (t := Finset.univ) (f := fun (x : KV 3) i => x i * x i)
      (fun i _ => (identity.apply i).mul (identity.apply i))
  have m : SmoothZ krad (belt gate 1) := by
    rw [funext krad_def]
    exact h.sqrt k fun _ b => by
      rw [← krad_sq]
      exact pow_ne_zero _ ((show 0 < gate from mul_pos (by norm_num) pos).trans_le b.1).ne'
  exact c.smooth.comp (((SmoothZ.const 2).mul m).div (.const ftn) k
    (fun _ _ => pos.ne')) k (fun _ _ => trivial)

lemma mask_low (h : srad x ≤ rim N 5.1) : mask ζ x = 0 := by
  rw [mask_eq]; exact c.low _ ((gauge_le ..).mpr h)

lemma crop_low (h : srad x ≤ rim N 5.1) (θ) : crop ζ f θ x = 0 := by
  rw [crop_eq, mask_low c h, zero_smul]

lemma crop_high (h : rim N 6 ≤ srad x) (θ) : crop ζ f θ x = f θ x := by
  rw [crop_eq, mask_eq, c.high, one_smul]
  exact (le_gauge ..).mpr (((rim_mono N).monotone (by norm_num)).trans h)

lemma district_of (hx : x ∈ band) (ne : mask ζ x ≠ 0) : x ∈ district N := by
  have i : rim N 5.1 < srad x := lt_of_not_ge fun h => ne (mask_low c h)
  exact shell_iff.mpr ⟨((rim_mono N).monotone (by norm_num)).trans i.le,
    (shell_iff.mp hx).2⟩

lemma crop_on {j θ} (hx : x ∈ band) (e : x ∈ district N → f θ x = j) :
    crop ζ f θ x = mask ζ x • j := by
  rw [crop_eq]
  by_cases z : mask ζ x = 0
  · simp [z]
  rw [e (district_of c hx z)]

lemma crop_equal {f' θ φ x'} (hx : x ∈ band)
    (m : mask ζ x' = mask ζ x) (e : x ∈ district N → f' φ x' = f θ x) :
    crop ζ f' φ x' = crop ζ f θ x := by
  rw [crop_on c hx (fun h => (e h).symm), crop_eq, m]

omit c

variable (r : Mandate N σ Q b ζ f)
include r

abbrev clipped (ζ : K → K) (f : LabTen) : Burden := (crop ζ f, 0)

lemma crop_smooth : SmoothT (crop ζ f) band where
  phase _ hx θ j h := crop_equal r.curtain hx rfl (fun d => r.smooth.phase _ d θ j h)
  time θ _ _ hx j h := crop_equal r.curtain hx (by rw [mask_at, mask_at]) (fun d => r.smooth.time θ _ _ d j h)
  smooth := by
    have m : SmoothZ (mask ζ) (district N) :=
      pre_vec Bridge.sp (film_smooth r.curtain) (fun _ hx => dist_sub N hx)
    exact earlier ((m.pre_snd (fun _ hx => hx.2)).smul r.smooth.smooth)
      (rim_mono N (by norm_num)) (fun _ _ h => crop_low r.curtain h _)

lemma crop_neat : NeatB ftn (clipped ζ f) where
  smooth := crop_smooth r
  symm θ x hx := by
    change (mask ζ x • f θ x).IsSymm
    by_cases h : mask ζ x = 0
    · simp [h]
    exact (r.symm θ x (district_of r.curtain hx h)).smul _
  deck θ t v hx := crop_equal r.curtain hx (by rw [mask_at, mask_at]) (r.deck θ t v)
  invt θ t v hx := by
    have e : mask ζ (ktx t (-v)) = mask ζ (ktx t v) := by rw [mask_at, mask_at, film_neg]
    change _ = mirDisk * crop ζ f θ _ * mirDisk
    rw [crop_eq, mul_smul_comm, smul_mul_assoc]
    change crop ζ f θ _ = _
    rw [crop_eq, e]
    by_cases z : mask ζ (ktx t v) = 0
    · simp [z]
    rw [r.invt _ _ _ (district_of r.curtain hx z)]
  neutral θ _ hx := crop_equal r.curtain (Logbook.sub hx) rfl (fun d => r.neutral θ _ ⟨d.1, hx.2⟩)
  screen := (neat_zero ftn).screen
  evenK := (neat_zero ftn).evenK

omit r

/-! ## Algebra of the defect -/

/-- Lab vector transmitted to the cabin, before applying the multiplier. -/
def blame (b : Burden) (f : LabTen) x :=
  b.1 0 x *ᵥ f 0 x *ᵥ dr x

def tariff (ζ : K → K) y := (2 * difZ ζ (srad y) 1) * (ftn^2/4)

lemma dr_lab (q : Seated Q) (y) :
    (cabinMat Q)⁻¹ᵀ *ᵥ dr y = (2 : K) • dr (toLab ftn Q y) := by
  rw [q.inv, cell_transpose, cell_vec, transpose_smul, transpose_transpose, dr,
    ktx_zero, ksp_ktx, smul_mulVec, mulVec_smul]
  rw [dr, q.lab_srad, q.lab, ksp_ktx, ← ktx_smul, mul_zero]
  rw [smul_smul, smul_smul, smul_smul]
  rw [_root_.mul_inv_rev, mul_assoc, mul_assoc, inv_mul_cancel₀ (half_pos pos).ne', mul_one]

lemma transmitted (q : Seated Q) (hy : y ∈ cabin) (b ζ f) :
    cutDefect Q b ζ f y =
      tariff ζ y • ((cabinMat Q)ᵀ *ᵥ blame b f (toLab ftn Q y)) := by
  have n := z_ne room ((q.lab_mem y).mpr hy)
  simp only [cutDefect, here, dome, inner, innerF, ← mulVec_mulVec,
    smul_mulVec, dr_lab q, mulVec_smul, smul_smul]
  rw [mulVec_mulVec _ (cabinMat Q), mul_nonsing_inv _ q.unit, one_mulVec]
  refine congrArg₂ (· • ·) ?_ rfl
  rw [tariff]
  field_simp
  ring

lemma defect_turn {R} (q : Seated Q) (s : Seated R) (hy : y ∈ cabin) (b ζ f) :
    cutDefect R b ζ f y = (via Q R)ᵀ *ᵥ cutDefect Q b ζ f (via Q R *ᵥ y) := by
  rw [transmitted s hy, transmitted q (into q s hy), point q, mulVec_smul, mulVec_mulVec,
    ← transpose_mul, Motion.mat q, tariff, tariff, radius q s]

include c in
lemma tariff_zero (h : srad y ≤ edge N 5) : tariff ζ y = 0 := by
  rw [tariff, low_deriv c h, mul_zero, zero_mul]

include c in
lemma seek (q : Seated Q) (hy : y ∈ cabin) (nz : tariff ζ y ≠ 0) :
    toLab ftn Q y ∈ district N := by
  have m := shell_iff.mp (Logbook.sub ((q.lab_mem _).mpr hy))
  refine shell_iff.mpr ⟨(le_gauge ..).mp ?_, m.2⟩
  rw [gauge_lab q]
  exact (lt_of_not_ge (fun h => nz (tariff_zero c h))).le

lemma inverted {u f} (h : InvtT f u) (hx : x ∈ u) :
    f 0 (parity x) = mirDisk * f 0 x * mirDisk := by
  simpa only [parity, ktx_ksp] using! h 0 (x 0) (ksp x) (by rwa [ktx_ksp])

lemma dr_par (x) : dr (parity x) = mirDisk *ᵥ dr x := by
  rw [mirror, dr, par_rad, parity, ksp_ktx, smul_neg, dr, parity, ksp_ktx, ktx_zero]

include r

lemma blame_par (hx : x ∈ district N) :
    blame b f (parity x) = mirDisk *ᵥ blame b f x := by
  rw [blame, inverted r.inside.neat.invt (dist_sub N hx), inverted r.invt hx, dr_par]
  have i (v) : mirDisk *ᵥ mirDisk *ᵥ v = v := by rw [mulVec_mulVec, mir_sq, one_mulVec]
  simp only [← mulVec_mulVec, i, blame]

lemma even : EvenV (cutDefect Q b ζ f) := by
  intro y hy
  have k : parity y ∈ cabin := ⟨by rw [par_rad]; exact hy.1, by rw [par_rad]; exact hy.2⟩
  have q := seat r.inside
  have e : toLab ftn Q (parity y) = parity (toLab ftn Q y) := by
    rw [q.lab, q.lab]
    simp only [parity, ktx_zero, ksp_ktx, mulVec_neg, smul_neg]
  rw [transmitted q k, transmitted q hy, e,
    show tariff ζ (parity y) = tariff ζ y by rw [tariff, par_rad];rfl,
    ← mirror (tariff ζ y • _), mulVec_smul]
  by_cases n : tariff ζ y = 0
  · simp [n]
  rw [blame_par r (seek r.curtain q hy n), mulVec_mulVec, mulVec_mulVec, q.C, cell_transpose,
    ← parityM_eq, Bridge.commute]

lemma wanted : Wanted N (cutDefect Q b ζ f) :=
  ⟨r.marks, r.width, fun _ _ l => by rw [cutDefect, high_deriv r.curtain l, mul_zero, zero_smul]⟩

omit r

/-! ## Differential identity -/

abbrev Raw (Q f) := innerF ftn Q f
abbrev invoice (Q ζ f) := innerB ftn Q (clipped ζ f)
def ticker (ζ : K → K) y := ζ (srad y)

lemma in_crop (q : Seated Q) (ζ f) :
    (invoice Q ζ f).1 = fun y => ticker ζ y • Raw Q f y := by
  funext y
  change innerF _ _ (crop _ _) _ = _
  rw [innerF, crop_eq, mask_eq, gauge_lab q, mul_smul_comm, smul_mul_assoc, smul_comm];rfl

include c

lemma div_mask (hy : y ∈ cabin) (g) {k : Inn} (h : niceM k y) (s : (k y).IsSymm) :
    divDen g (fun x => ticker ζ x • k x) y =
      difZ ζ (srad y) 1 • (k y *ᵥ dr y) + ticker ζ y • divDen g k y := by
  have p : 0 < srad y := lt_of_lt_of_le (by norm_num) hy.1
  have a : HolAt ζ (srad y) := let ⟨_, l⟩ := c.smooth; ⟨_, l.hol _ trivial⟩
  have b : HolAt srad y := let ⟨_, l⟩ := exists_low p.ne'; ⟨_, hol_srad l⟩
  have n : nice (ticker ζ) y := a.comp b
  have d (i) : Cal.D i (ticker ζ) y = dr y i * difZ ζ (srad y) 1 := by
    refine ((b.hasDifZ (Pi.single i 1)).comp a).difZ.trans ?_
    simpa only [difZ_srad p, dotProduct_single_one, smul_eq_mul, mul_one]
      using a.difZ_dir_smul (dr y i) 1
  funext i
  simp only [divDen, EE.divDen, dm_smul n h, d, Matrix.add_apply, Matrix.smul_apply, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul, Finset.sum_add_distrib, mulVec, dotProduct, mul_add, Finset.mul_sum, add_assoc]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl ?_) (congrArg₂ (· + ·) rfl
    (Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ => mul_left_comm ..))))
  intro j _
  rw [s.apply]; ring

lemma inlet_zero (q : Seated Q) (l : srad y ≤ edge N 5) :
    (invoice Q ζ f).1 =ᶠ[hood y] 0 := by
  rw [hood_zoom, in_crop q]
  have k : srad y < edge N 5.1 := l.trans_lt (by
    unfold edge; gcongr
    · exact mon_pos _
    · norm_num)
  filter_upwards [near_outer k] with x hx
  rw [ticker, c.low _ hx.le, zero_smul];rfl

omit c
include r

lemma raw_info (hy : y ∈ cabin) (h : edge N 5 ≤ srad y) :
    niceM (Raw Q f) y ∧ (Raw Q f y).IsSymm ∧
    divDen (here Q b).1 (Raw Q f) y = 0 := by
  have i := r.inside
  have q := seat i
  let u := shell (rim N 5) middle
  have m := (q.lab_mem y).mpr hy
  have k : toLab ftn Q y ∈ u := by
    apply shell_iff.mpr
    refine ⟨(le_gauge ..).mp ?_, (shell_iff.mp m).2⟩
    rwa [gauge_lab q]
  have w : u ⊆ district N := fun _ j => ⟨j.1, j.2.trans room.le⟩
  have l : Calm σ.ν (toLab ftn Q y) f :=
    Bridge.calm (gate_nn.trans (gate_le N (by norm_num))) (rim_lt i.worthy (by norm_num))
      (r.smooth.mono w).smooth r.neutral
      (fun _ j => r.symm 0 _ (w j)) σ.ν _ k
  refine ⟨niceM_zoom.mpr ?_, ?_, (q.div_eq (Logbook.calm i i.neat m) l
    (z_ne room m) (Logbook.det i _ m) 0).trans ?_⟩
  · have a : HolAt (toLab ftn Q) y := by rw [q.lab_matrix]; exact HolAt.id.linear (toLin' _)
    have b := (HolAt.const (ftn^2/8)).mul (((hol_z _).comp a).pow 2)
    exact b.smul (((HolAt.const _).mul (l.hol.comp a)).mul (.const _))
  · rw [Raw, innerF]
    simp [Matrix.IsSymm, transpose_mul, (r.symm 0 _ (w k)).eq, mul_assoc]
  · rw [r.div _ _ (w k), mulVec_zero, smul_zero]

lemma neat_invoice : Neat cycle (invoice Q ζ f) :=
  ((ops r.inside).inward (crop_neat r)).1

lemma invoice_div (hy : y ∈ cabin) :
    (2 : K) • ((here Q b).1 y *ᵥ divDen (here Q b).1 (invoice Q ζ f).1 y) =
      cutDefect Q b ζ f y := by
  have q := seat r.inside
  rcases le_total (srad y) (edge N 5) with l|l
  · have e : divDen (here Q b).1 (invoice Q ζ f).1 y = 0 :=
      ((divDen_linear _).congr (cabin_nice (neat_invoice r) hy)
        (inlet_zero r.curtain q l)).trans ((divDen_linear _).zero _)
    rw [e, mulVec_zero, smul_zero,
        cutDefect, low_deriv r.curtain l, mul_zero, zero_smul]
  obtain ⟨n, s, e⟩ := raw_info r hy l
  rw [in_crop q, div_mask r.curtain hy _ n s, e, smul_zero, add_zero, mulVec_smul, smul_smul];rfl

lemma quiet_face (t n) : (invoice Q ζ f).1 (face t n) = 0 :=
  hood_self (x := face t n) (p := fun y => (invoice Q ζ f).1 y = 0) (inlet_zero r.curtain (seat r.inside) (by
    rw [Spy.face_srad, edge]; linarith only [mon_pos N.q.width]))

lemma invoice_charges (t) :
    timeCharge (here Q b) (invoice Q ζ f) t = 0 ∧
    axisCharge (here Q b) (invoice Q ζ f) t = 0 := by
  have e g X : flux g (invoice Q ζ f).1 X t = flux g (0 : Pair).1 X t := by
    rw [flux, flux]
    refine congrArg (18 * ·) (integralZ_congr fun n _ => ?_)
    dsimp only; rw [quiet_face r];rfl
  have k := compat_zero r.inside.wide.neat
  exact ⟨by rw [timeCharge, e]; exact k.time t,
    by rw [axisCharge, e]; exact k.axis t⟩

/-! ## Repair -/

abbrev parts (N Q b ζ f) := patch N (here Q b) (cutDefect Q b ζ f)
abbrev outlet (N Q b ζ f) := outerB ftn Q (parts N Q b ζ f)

lemma repair : Repair N (here Q b) (cutDefect Q b ζ f) :=
  (panel r.inside).repair (wanted r)

lemma low : edge N 6 < 4 := edge_lt r.inside.worthy le_rfl

lemma neat : NeatB ftn (prepay N Q b ζ f) :=
  let p := repair r
  neat_add (crop_neat r) ((ops r.inside).outward p.wide.neat
    (p.even (here_even r.inside r.inside.neat) (even r)) p.short (low r))

lemma outer (θ) (hx : x ∈ shell (rim N 6) 1) :
    (prepay N Q b ζ f).1 θ x = f θ x := by
  have k := (shell_iff.mp hx).1
  have e : (outlet N Q b ζ f).1 θ x = 0 :=
    (ops r.inside).outer_short (repair r).short x (rim_sub N (by norm_num) hx) (rim_eq N 6 ▸ k) θ
  change crop ζ f θ x + (outlet N Q b ζ f).1 θ x = _
  rw [e, add_zero, crop_high r.curtain k]

lemma repaired :
    Compat (here Q b) (invoice Q ζ f + parts N Q b ζ f) := by
  have a := charges r.inside.wide.neat
  have p := repair r
  have n := neat_invoice r
  have k : Neat cycle (parts N Q b ζ f) := p.wide.neat
  constructor
  · intro y hy
    refine ((divDen_linear _).add (cabin_nice n hy) (cabin_nice k hy)).trans ?_
    have cancel (v) (h : (2 : K) • ((here Q b).1 y *ᵥ v) = 0) : v = 0 := by
      have e := congrArg (((here Q b).1 y)⁻¹ *ᵥ ·) ((smul_eq_zero_iff_right two_ne_zero).mp h)
      rwa [mulVec_mulVec, nonsing_inv_mul _ ((lock r.inside).active.hold.1 _ hy).isUnit,
        one_mulVec, mulVec_zero] at e
    apply cancel
    rw [mulVec_add, smul_add, invoice_div r hy, parts, p.div _ hy, add_neg_cancel]
  · intro t; rw [a.time_add n k, Pi.add_apply, (invoice_charges r t).1, parts, p.time, add_zero]
  · intro t; rw [a.axis_add n k, Pi.add_apply, (invoice_charges r t).2, parts, p.axis, add_zero]

lemma dist : exterior ⊆ district N := outer_band r.inside.worthy (by norm_num)
lemma dist₆ : exterior ⊆ shell (rim N 6) 1 := outer_band r.inside.worthy le_rfl

lemma compatible : Compatible σ Q b (prepay N Q b ζ f) := by
  have i := r.inside
  apply Logbook.split i (neat r) _ (r.smooth.mono (dist r))
    (fun _ _ hx => outer r _ (dist₆ r hx))
    (fun _ _ hx => r.div _ _ (dist r hx))
  refine compat_congr i.wide.neat ((neat_invoice r).add (repair r).wide.neat)
    ((ops i).inward (neat r)).1 (repaired r) ?_
  rw [prepay, prepared, inner_add]
  exact (Same.refl _).add ((ops i).inner_outer _).symm

lemma balance {χ h} (q : Quiet N σ Q b χ) (t : Tangent N σ Q b h)
    (e : SameB ftn (dLoad N σ Q b χ h) (-prepay N Q b ζ f))
    (m : dmom σ b.1 h.1 = 0) :
    Balance σ (mom σ b.1) (dDrive σ h.1) := by
  have i := r.inside
  have s (θ) : Set.EqOn (linRes σ.ν b.1 h.1 θ) ((-f) θ) exterior := by
    intro x hx
    rw [← d_outer i q.tone t _ _ (outer_band i.worthy (by norm_num) hx), e.1 θ x (beyond hx),
      Prod.fst_neg, Pi.neg_apply, Pi.neg_apply, outer r θ (dist₆ r hx)];rfl
  apply force_balance q t m
  · intro θ x hx
    rw [s θ ⟨room.le.trans hx.1, hx.2⟩, Pi.neg_apply, Pi.neg_apply, r.wall _ _ hx, neg_zero]
    rfl
  · intro φ
    have k := gate_le N (show (0 : K) ≤ 5 by norm_num)
    rw [replacePhase i.neat φ k (rim_lt i.worthy (by norm_num)).le
      (response i t).toSmoothT r.smooth.neg s]
    exact ((phasePair_linear_right (gate_nn.trans k) (fee i.worthy).le
      (i.neat.smooth.mono (dist_sub N)) φ).neg r.smooth).trans (by rw [r.phase, Pi.zero_apply, neg_zero])

lemma paid : Prepaid N σ Q b ζ f :=
  ⟨wanted r, even r, neat r, compatible r, fun _ _ => outer r _, balance r⟩

/-! ## Retracing -/

lemma translate {φ b' f'} (s : Mandate N σ Q b' ζ f')
    (t : Translate φ b b')
    (e : ∀ θ x, x ∈ district N → f' θ x = f (θ+φ) x) :
    Translate φ (prepay N Q b ζ f) (prepay N Q b' ζ f') := by
  have i := r.inside
  have q := seat i
  have lab {x} (hx : x ∈ innerShell) : b'.1 0 x = b.1 0 x :=
    (t.bulk _ _ (Logbook.sub hx)).trans (i.neat.neutral _ _ hx)
  have c : Same (here Q b') (here Q b) := by
    refine ⟨fun y hy => ?_, t.screen⟩
    simp only [here, dome, inner, lab ((q.lab_mem y).mpr hy)]
  have d : Set.EqOn (cutDefect Q b' ζ f') (cutDefect Q b ζ f) cabin := by
    intro y hy
    rw [transmitted q hy, transmitted q hy]
    by_cases n : tariff ζ y = 0
    · rw [n, zero_smul, zero_smul]
    have h := (q.lab_mem y).mpr hy
    have k := seek r.curtain q hy n
    rw [blame, lab h, e _ _ k, r.neutral _ _ ⟨k.1, h.2⟩];rfl
  have o : SameB ftn (outlet N Q b' ζ f') (outlet N Q b ζ f) :=
    (ops i).outer_congr ((panel s.inside).patch_congr i.ready c (wanted s) (wanted r) d)
  constructor
  · intro θ x hx
    exact congrArg₂ (· + ·) (crop_equal r.curtain hx rfl (e θ x)) (o.1 θ x hx)
  · exact congrArg (0 + ·) o.2

omit r

/-! ## Moving-frame construction -/

structure Route (N : Panel) (σ : Speed) (G : K → Frame)
    (b : K → Burden) (ζ : K → K) (f : K → LabTen) : Prop where
  permit : ∀ z ∈ delta, Mandate N σ (G z) (b z) ζ (f z)
  path : PathB ftn b
  arc : Arc G
  small : ∀ z ∈ delta, High N.q.width (G z - G 0)
  lab : ∀ θ x, x ∈ district N → Arc (fun z => f z θ x)
  cost : ∃ u, ∀ z ∈ delta, CostF u (cutDefect (G z) (b z) ζ (f z))

namespace Route
variable {G : K → Frame} {B : K → Burden} {F : K → LabTen}
variable (m : Route N σ G B ζ F)
include m

lemma base : Mandate N σ (G 0) (B 0) ζ (F 0) := m.permit _ zero_mem_delta

lemma curve : Wheel N σ G B :=
  ⟨fun _ h => (m.permit _ h).inside, m.path, m.arc, m.small⟩

lemma rolls : Spins N.q.width G := m.curve.spins

lemma path_defect : PathF (fun z => cutDefect (G z) (B z) ζ (F z)) := by
  intro y hy
  apply arc_diag (fun t u => cutDefect (G u) (B t) ζ (F t) y)
  · intro t ht
    have a := (m.rolls.eval (m.permit t ht).width.reg.hol ht (subset_kThick hy)).1
    exact (arc_mulVec (arc_tr (m.rolls.out (G t))) a).congr fun _ hu =>
      (defect_turn (m.rolls.seated _ ht) (m.rolls.seated _ hu) hy _ _ _).symm
  · intro u hu
    have q := m.rolls.seated _ hu
    simp only [transmitted q hy]
    by_cases n : tariff ζ y = 0
    · simp only [n, zero_smul]; exact .const _
    have k := seek m.base.curtain q hy n
    exact (Arc.const _).smul (arc_mulVec (.const _)
      (arc_mulVec (m.path.bulk _ _ (dist_sub N k)) (arc_mulVec (m.lab _ _ k) (.const _))))

lemma path_parts : PathPair (fun z => parts N (G z) (B z) ζ (F z)) :=
  let ⟨_, h⟩ := m.cost
  RelayTheory.path_patch m.curve.ready (fun _ ht => ⟨wanted (m.permit _ ht), h _ ht⟩) m.path_defect

lemma fetch (hx : x ∈ innerShell) :
    Arc (fun z => (parts N (G z) (B z) ζ (F z)).1 (toCabin ftn (G z) x)) := by
  have h {t} (ht : t ∈ delta) : toCabin ftn (G t) x ∈ cabin :=
    ((m.rolls.seated _ ht).cabin_mem x).mpr hx
  apply arc_diag (fun t u => (parts N (G t) (B t) ζ (F t)).1 (toCabin ftn (G u) x))
  · intro t ht
    have k := (repair (m.permit t ht)).wide.bulk.reg
    apply (m.rolls.eval k.hol ht (subset_kThick (h ht))).2.congr
    intro u hu
    dsimp only
    rw [back (m.rolls.seated _ hu) (m.rolls.seated _ ht)]
  · exact fun _ hu => m.path_parts.bulk _ (h hu)

lemma deliver (θ) (hx : x ∈ band) :
    Arc (fun z => (outlet N (G z) (B z) ζ (F z)).1 θ x) := by
  simp only [outlet, outerB, outerF]
  split
  · rename_i low
    have a := m.fetch (shell_iff.mpr ⟨(shell_iff.mp hx).1, low⟩)
    exact (Arc.const _).smul ((m.rolls.arcMat.mul a).mul (arc_tr m.rolls.arcMat))
  · exact .const _

lemma lab_crop (θ) (hx : x ∈ band) :
    Arc (fun z => crop ζ (F z) θ x) := by
  by_cases k : mask ζ x = 0
  · simp only [crop_eq, k, zero_smul]; exact .const _
  exact (Arc.const _).smul (m.lab _ _ (district_of m.base.curtain hx k))

lemma paid_path : PathB ftn (fun z => prepay N (G z) (B z) ζ (F z)) where
  bulk θ _ hx := (m.lab_crop θ hx).add (m.deliver θ hx)
  screen := by
    change PathK (fun z => 0 + (parts N (G z) (B z) ζ (F z)).2)
    simp only [zero_add]
    exact m.path_parts.screen

end Route
end Prepayment

theorem makeForceTheory : ForceTheory where
  prepaid := Prepayment.paid
  prepay_path r p a h f c := Prepayment.Route.paid_path ⟨r, p, a, h, f, _, c⟩
  prepay_translate r s t e := Prepayment.translate r s t e

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Screen.Kin.makeForceTheory

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Kin
