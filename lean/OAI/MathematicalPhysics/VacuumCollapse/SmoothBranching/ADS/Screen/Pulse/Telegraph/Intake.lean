module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Pulse.JointGate
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Pulse.Telegraph.Sort

/-!
# Initializing dispatch

## Taking in the cargo

Passing from the input packet representation (which carries ρ² weights
and does not divide at the wall) to actual contravariant packets for
the dispatch iteration, before the final cropping and repair.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Pulse.Telegraph

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

section

open ZoomCalc Wave Wave.Lab Kin
open scoped Matrix FastAdd

open Ext Filter

variable [Request] [Design] [Block] [Loom]

/-! ### Geometry -/

section
omit [Loom]

lemma kZ_rad (x) : kZ x = 2 / (1 + krad (space x) ^ 2) - 1 := by rw [krad_sq]; rfl

lemma wall_iff (x) : x ∈ shell 1 1 ↔ kZ x = 0 := by
  change krad (space x) ∈ Set.Icc 1 1 ↔ _
  rw [kZ_rad, Set.Icc_self, Set.mem_singleton_iff, sub_eq_zero,
    div_eq_iff (by positivity), ← sq_eq_sq₀ (krad_nonneg _) zero_le_one]
  constructor <;> intro h <;> linarith

lemma kZ_flip (t y) : kZ (ktx t (-y)) = kZ (ktx t y) := by
  have e y : space (ktx t y) = y := ksp_ktx ..
  rw [kZ_rad, kZ_rad, e, e, krad_neg]

lemma rho_flip (t y) : rhoDisk (ktx t (-y)) = rhoDisk (ktx t y) := by
  have e y : space (ktx t y) = y := ksp_ktx ..
  unfold rhoDisk; rw [e, e, krad_neg]

lemma shell_flip {r R t y} (h : ktx t y ∈ shell r R) : ktx t (-y) ∈ shell r R := by
  change krad (ksp _) ∈ Set.Icc r R at h ⊢
  rw [ksp_ktx] at h ⊢; rwa [krad_neg]

lemma buffer_above (w) : gate < buffer w 5 := by
  unfold gate buffer
  nlinarith [mul_pos (mon_pos life) (mon_pos w)]

lemma shell5_subset (w) : shell5 w ⊆ field :=
  fun _ hx => ⟨(buffer_above w).le.trans hx.1, hx.2⟩

lemma narrow {w : ℝ} (hw : 0 < w) : 3 + 6 * mon w < 4 := by
  have h : 6 * mon w < 1 := by zprice +sign [hw]
  linarith

lemma buffer_below {w : ℝ} (hw : 0 < w) : buffer w 5 < 2*ftn := by
  have h : 3 + 5 * mon w < 4 := by linarith [narrow hw, mon_pos w]
  unfold buffer
  nlinarith [mul_lt_mul_of_pos_left h (mon_pos life)]

lemma early_support {w x} (hx : x ∈ field)
    (h : earlyValve w (rhoDisk x / ftn) ≠ 0) : x ∈ shell5 w := by
  refine ⟨?_, hx.2⟩
  by_contra! sm
  apply h
  unfold earlyValve; apply K.smoothTransition.zero_of_nonpos
  suffices (rhoDisk x / ftn - 3) / mon w < 5 by linarith
  rw [div_lt_iff₀ (mon_pos _), sub_lt_iff_lt_add, div_lt_iff₀ (mon_pos _)]
  unfold rhoDisk
  unfold buffer at sm
  linarith

lemma early_one {w r} (h : 3 + 5.2 * mon w ≤ r) : earlyValve w r = 1 := by
  apply K.smoothTransition.one_of_one_le
  suffices (5.2 : K) ≤ (r - 3) / mon w by linarith
  rw [le_div_iff₀ (mon_pos _)]; linarith

lemma rho_positive {x} (hx : x ∈ field) : 0 < rhoDisk x :=
  mul_pos (by norm_num) (pad_gate.1.trans_le hx.1)

lemma price_radius {x} (hx : x ∈ field) : Price (-life) (rhoDisk x)⁻¹ := by
  have h := hx.1
  have e : ftn ≤ rhoDisk x := by
    unfold gate at h; unfold rhoDisk; linarith [mon_pos life]
  zprice +sign [e]

/-! ### Raising and symmetries -/

def pack (g h : KMat 4 4) (r : K) :=
  (2 * Cal.rt g.det / r) • EE.raise g⁻¹ h

lemma pack_sym {g h : KMat 4 4} (hg : g.IsSymm) (hh : h.IsSymm) (r) :
    (pack g h r).IsSymm := by
  unfold pack Matrix.IsSymm EE.raise
  rw [Matrix.transpose_smul, Matrix.transpose_mul, Matrix.transpose_mul,
    hg.inv.eq, hh.eq, mul_assoc]

lemma mir_sq : mirDisk * mirDisk = 1 := by
  rw [mirDisk, Matrix.diagonal_mul_diagonal]
  refine Eq.trans ?_ Matrix.diagonal_one
  congr; funext i; cases i using Fin.cases <;> simp

lemma pack_mirror (g h : KMat 4 4) (r : K) :
    pack (mirDisk * g * mirDisk) (mirDisk * h * mirDisk) r =
    mirDisk * pack g h r * mirDisk := by
  have det : (mirDisk * g * mirDisk).det = g.det := by
    rw [Matrix.det_mul, Matrix.det_mul, mul_right_comm, ← Matrix.det_mul,
      mir_sq, Matrix.det_one, one_mul]
  have mul (x y : KMat 4 4) :
      mirDisk * x * mirDisk * (mirDisk * y * mirDisk) = mirDisk * (x*y) * mirDisk := by
    rw [← mul_assoc, ← mul_assoc, mul_assoc _ mirDisk mirDisk, mir_sq, mul_one, mul_assoc mirDisk]
  unfold pack EE.raise
  rw [det, Matrix.mul_inv_rev, Matrix.mul_inv_rev, Matrix.inv_eq_left_inv mir_sq,
    ← mul_assoc mirDisk g⁻¹, mul, mul, Matrix.mul_smul, Matrix.smul_mul]

end

/-! ### Vertical test -/

def ray (t : K) (n : KS2) (z : K) := ktx t ((1+z) • n.val)

abbrev Vertical (f : LabTen) :=
  ∀ θ t n, HolAt (fun z => f θ (ray t n z)) 0

section
omit [Loom]

lemma ray_hol (t n) : HolAt (ray t n) 0 := by
  have k : Hol (fun z : K => (1+z) • n.val) (disc 0 0) :=
    .smul (.add (.const _) .id) (.const _)
  refine ⟨0, ?_⟩
  intro φ ha hm i
  cases i using Fin.cases
  · exact .const t
  · rename_i i; exact (k ha hm) i

lemma ray_wall {r} (h : r ≤ 1) (t n) : ray t n 0 ∈ shell r 1 := by
  simp only [ray, add_zero, one_smul]; exact shell_wall h t n

lemma ray_width {w : ℝ} (hw : 0 < w) (t n) :
    HolAt (fun z => rhoDisk (ray t n z) ^ 2 *
      earlyValve w (rhoDisk (ray t n z) / ftn)) 0 := by
  have h : HolAt (fun z : K => (2*(1+z)) ^ 2) 0 :=
    ((HolAt.const _).mul ((HolAt.const _).add .id)).pow _
  apply h.congr
  filter_upwards [eventually_high_nhdsZ 0] with z hz
  have lo : (1:K)/2 < 1+z := by
    have e : |z| < 1/2 := by zprice +sign [hz]
    linarith [(abs_lt.mp e).1]
  have s : space (ray t n z) = (1+z) • n.val := ksp_ktx ..
  have e : rhoDisk (ray t n z) = 2*(1+z) := by
    rw [rhoDisk, s, krad_smul, n.krad_val, abs_of_pos (by linarith), mul_one]
  have four : 4*ftn < 1 := by zprice +sign []
  rw [e, early_one, mul_one]
  exact le_trans (b:=4) (by linarith [narrow hw, mon_pos w])
    ((le_div_iff₀ (mon_pos _)).mpr (by linarith))

end

lemma vertical_bulk [ArcTheory] [IntegrationTheory] [TimeTheory]
    {ν : Phase} {f : LabTen} (hf : SmoothT f field)
    (hv : Price 0 ν) (a : Comb) : Vertical (a.bulk ν f) := by
  intro θ t n
  obtain ⟨p, h⟩ := hf.smooth
  let g := stamp ν f (θ-t • ν)
  have k : HolAt (fun x => a.run (run g x) t) (ray 0 n 0) :=
    ⟨p, hol_filter (stamp_regular h hv _) (ray_wall pad_gate.2.le _ _) a t⟩
  refine (k.comp (ray_hol ..)).congr (.of_forall (fun z => ?_))
  simp only [g, line_run, ray, ksp_ktx, ktx_zero, add_zero, Comb.bulk_at]

/-! ### Bulk clauses -/

variable [Tidy] [Solo]

abbrev RequestForm (R : Radio) (v : ℝ) (f : LabTen) :=
  Force R.P R.Q R.q.width R.σ.ν R.g R.G v f

def shutter (R : Radio) (x : KV 4) :=
  earlyValve R.q.width (rhoDisk x / ftn)

def lower (R : Radio) (f : LabTen) : LabTen :=
  fun θ x => (rhoDisk x ^ 2 * shutter R x / (2 * EE.Spot.vol (R.g θ) x)) •
    EE.raise (R.g θ x) (toRes R.g f θ x)

variable {R : Radio} {T : BandSpec} {v : ℝ} {f g : LabTen} {x : KV 4}

omit [Tidy] [Solo] in
lemma aperture (hx : x ∈ field) (h : shutter R x ≠ 0) : x ∈ shell5 R.q.width :=
  early_support hx h

variable [Kiosk.Feedback] [BoxTheory]

section
variable (hr : R.OK) (hf : RequestForm R v f)
include hr hf

lemma res_symm (θ x) (hx : x ∈ shell5 R.q.width) : (toRes R.g f θ x).IsSymm :=
  pack_sym (hr.tested.quiet.neat.symm _ _ (shell5_subset _ hx)) (hf.symm _ _ hx) _

lemma res_deck : DeckT (toRes R.g f) (shell5 R.q.width) := by
  intro θ t y hy
  change pack (R.state.1 _ _) (f _ _) (kZ _ ^ 4) =
    pack (R.state.1 _ _) (f _ _) (kZ _ ^ 4)
  rw [hr.tested.quiet.neat.deck _ _ _ (shell5_subset _ hy), hf.deck _ _ _ hy,
    depths, depths y t]

lemma res_invt : InvtT (toRes R.g f) (shell5 R.q.width) := by
  intro θ t y hy
  change pack (R.state.1 _ _) (f _ _) (kZ _ ^ 4) =
    mirDisk * pack (R.state.1 _ _) (f _ _) (kZ _ ^ 4) * mirDisk
  rw [hr.tested.quiet.neat.invt _ _ _ (shell5_subset _ hy), hf.invt _ _ _ hy,
    kZ_flip, pack_mirror]

end

omit [Tidy] [Kiosk.Feedback] [BoxTheory] in
lemma res_wall (R : Radio) (f : LabTen) (θ x) (hx : x ∈ shell 1 1) :
    toRes R.g f θ x = 0 := by
  simp [toRes, (wall_iff _).mp hx]

variable [Cal.ZoomTheory]

lemma vol_ne (hr : R.OK) (θ) (hx : x ∈ field) : EE.Spot.vol (R.g θ) x ≠ 0 :=
  Cal.rt_ne (hr.tested.det θ x hx).low.ne_zero

lemma lower_eq (hr : R.OK) (f : LabTen) (θ) (hx : x ∈ field) :
    lower R f θ x = (rhoDisk x ^ 2 * shutter R x / kZ x ^ 4) • f θ x := by
  have det := isUnit_iff_ne_zero.mpr (hr.tested.det θ x hx).low.ne_zero
  unfold lower toRes EE.raise
  rw [Matrix.mul_smul, Matrix.smul_mul, ← mul_assoc (R.g θ x),
    ← mul_assoc (R.g θ x), Matrix.mul_nonsing_inv _ det,
    one_mul, mul_assoc, Matrix.nonsing_inv_mul _ det, mul_one, smul_smul]
  have v := vol_ne hr θ hx
  congr 1
  field_simp

lemma restore (hr : R.OK) (f : LabTen) (θ) (hx : x ∈ field) :
    R.spread (lower R f) θ x = shutter R x • toRes R.g f θ x := by
  rw [Radio.spread, lower_eq hr f θ hx, toRes]
  unfold EE.raise
  rw [Matrix.mul_smul, Matrix.smul_mul, smul_smul, smul_smul]
  have v := (rho_positive hx).ne'
  congr 1
  field_simp

def Echoes (f g : LabTen) : Prop :=
  ∀ θ x, x ∈ field → f θ x = g θ x

structure Sound (f : LabTen) : Prop where
  sym : Comb.SymBulk f
  invt : InvtT f field

omit [Tidy] [Solo] [Kiosk.Feedback] [BoxTheory] [Cal.ZoomTheory] in
lemma Sound.mimic (hf : Sound f) (e : Echoes g f) : Sound g := by
  constructor
  · intro θ x hx
    rw [e _ _ hx]; exact hf.sym _ _ hx
  · intro θ t y hy
    rw [e _ _ (shell_flip hy), e _ _ hy]; exact hf.invt _ _ _ hy

omit [Cal.ZoomTheory] in
lemma Sound.spread (hf : Sound f) (hr : R.OK) : Sound (R.spread f) := by
  refine ⟨fun θ _ hx => pack_sym (hr.tested.quiet.neat.symm θ _ hx)
    (hf.sym θ _ hx) _, ?_⟩
  intro θ t y hy
  change pack (R.state.1 _ _) (f _ _) (rhoDisk _ ^ 2) = _
  rw [hr.tested.quiet.neat.invt _ _ _ hy, hf.invt _ _ _ hy, rho_flip, pack_mirror]
  rfl

section
variable (hr : R.OK) (hf : RequestForm R v f)
include hr hf

lemma lower_sound : Sound (lower R f) := by
  constructor
  · intro θ x hx
    rw [lower_eq hr _ _ hx]
    by_cases h : shutter R x = 0
    · rw [h, mul_zero, zero_div, zero_smul]; exact Matrix.isSymm_zero
    · exact (hf.symm _ _ (aperture hx h)).smul _
  · intro θ t y hy
    rw [lower_eq hr _ _ (shell_flip hy), lower_eq hr _ _ hy]
    unfold shutter
    rw [rho_flip, kZ_flip]
    rw [Matrix.mul_smul, Matrix.smul_mul]
    by_cases h : shutter R (ktx t y) = 0
    · unfold shutter at h; simp [h]
    · rw [hf.invt _ _ _ (aperture hy h)]

lemma fourth (hg : Received R.stage v f g) (θ) (hx : x ∈ field) :
    g θ x = kZ x ^ 4 • lower R f θ x := by
  rw [hg.eq θ x hx, lower_eq hr _ _ hx]
  by_cases h : kZ x = 0
  · rw [hf.wall _ _ ((wall_iff x).mpr h)]
    simp
  · rw [smul_smul, mul_div_cancel₀ _ (pow_ne_zero _ h)]; rfl

lemma vertical_lower [HearTheory] [ArcTheory] : Vertical (lower R f) := by
  have hw : 0 < R.q.width := lt_of_lt_of_le (by zprice []) hr.enabled.worthy.width_lo
  intro θ t n
  let x := ray t n 0
  have hx₀ : x ∈ shell5 R.q.width := ray_wall ((buffer_below hw).trans room).le t n
  have hx := shell5_subset _ hx₀
  have τ : x ∈ R.range.thru ftn := field_thru _ hx
  have h : HolAt (R.g θ) x :=
    ⟨_, holT_right (hr.tested.full.regularZ hr.tested.valid) θ x τ⟩
  have k : HolAt (EE.Spot.vol (R.g θ)) x :=
    ⟨_, holT_right (hr.tested.vol.regularZ hr.tested.valid) θ x τ⟩
  have l : HolAt (toRes R.g f θ) x :=
    let ⟨_, b⟩ := hf.smooth.smooth
    ⟨_, holT_right b θ x hx₀⟩
  unfold lower shutter EE.raise
  have r := ray_hol t n
  exact ((ray_width hw t n).div ((HolAt.const _).mul (k.comp r))
    (mul_ne_zero (by norm_num) (vol_ne hr θ hx))).smul (((h.mul l).mul h).comp r)

end

end

section
open ZoomCalc Wave Wave.Lab Kin
open scoped Matrix FastAdd

/-! ### Dividing the packets

We use the packet division rule twice:

* First get a through-width representative of the factor after division,
  using a vertical wall test with no width requirements.
* Now take a shelf. Before division we have a parcel at the shelf settings.
  Our through-width representative ensures the filtered factor will have
  the vertical test too. Divide again for a parcel with the right settings.

This little procedure saves needing any uniform-width nonvanishing
in the first vertical test. -/

variable [Request] [Design] [Block] [Loom]
  {R : Radio} {T : BandSpec} {v : ℝ} {f g h : LabTen}

lemma filter_fourth (a : Comb) (ν : Phase)
    (e : ∀ θ x, x ∈ field → g θ x = kZ x ^ 4 • h θ x)
    (θ x) (hx : x ∈ field) :
    a.bulk ν g θ x = kZ x ^ 4 • a.bulk ν h θ x := by
  have hx : Pad (ksp x) := hx
  have k := depths (ksp x) (x 0); rw [ktx_ksp] at k
  have l (φ) :
      line ν g φ (ksp x) = fun t => kZ x ^ 4 • line ν h φ (ksp x) t := by
    funext t
    rw [line, stamp_apply, e _ _ (hx.mem t), depths, ← k]
    rfl
  rw [← line_back ν (a.bulk ν g) θ x, ← line_back ν (a.bulk ν h) θ x,
    a.bulk_line, l, a.smul, a.bulk_line]

def Value (v : ℝ) (h : LabTen) :=
  ∀ θ x, x ∈ field → Price v (h θ x)

lemma Value.mimic (hh : Value v h) (e : Echoes g h) : Value v g := by
  intro θ x hx; rw [e _ _ hx]; exact hh _ _ hx

lemma Value.sliceValue [GenericTheory] [TimeTheory] [IntegrationTheory]
    (hh : Value v h) (k : SmoothT h field) (ν : Phase) (ht : T.OK) :
    Value v ((slice T).bulk ν h) := by
  intro θ x hx
  have hx : Pad (ksp x) := hx
  rw [← line_back ν ((slice T).bulk ν h) θ x, Comb.bulk_line]
  exact (slice_thin ht).price (line_lifts k _ _ hx) (fun u _ => hh _ _ (hx.mem u))

lemma recv_slice {S : Stage} (hg : Received S v f g) (ht : T.OK) :
    Parcel S T ((slice T).bulk S.ν g) := by
  unfold slice cap
  split
  · split
    next top =>
      rw [Comb.bulk_sub, Comb.bulk_all]
      exact hg.high _ ht top
    · exact hg.gap _ ht
  next lo => exact hg.low _ ht (Bool.eq_false_iff.mpr lo)

omit [Loom] in
lemma top_spec : ∃ T : BandSpec, T.OK ∧ T.lower = false ∧ T.h = pitchExp := by
  let T := BandSpec.mk pitchExp pitchExp 12 (s 445) pitchExp false
  refine ⟨T, ⟨?_, le_rfl, le_rfl, ?_, le_rfl, ⟨le_rfl, ?_⟩, ?_⟩, rfl, rfl⟩
  · exact sub_le_self _ (by norm_num)
  · exact (base_min 0).trans (base_lt 0).le
  · dsimp [T]; zprice []
  · norm_num [T]

variable [Tidy] [Solo]

omit [Tidy] in
lemma spread_sub (R : Radio) (g h : LabTen) :
    R.spread (g - h) = R.spread g - R.spread h := by
  funext θ x
  simp only [Radio.spread, Ext.EE.raise, Pi.sub_apply, mul_sub, sub_mul, smul_sub]

variable [HearTheory] [Kiosk.Feedback] [BoxTheory]

lemma spread_packet (hr : R.OK) (ht : T.OK)
    (p : Parcel R.stage T h) (s : Sound h) (k : Value (v-8*life) h) :
    Boxed R.stage T (R.spread h, 0) ∧ Value (v-10*life) (R.spread h) := by
  have hand := hr.handling ht
  have sg := s.spread hr
  refine ⟨hand.make (hr.tested.expand ht p) hand.zero.compact
    sg.sym sg.invt hand.zero.neat.evenK, ?_⟩
  intro θ x hx
  have hx' : x ∈ Hear.fieldSet ftn := field_set ▸ hx
  have pi : Price 0 (R.g θ x)⁻¹ := hr.tested.inv.price θ x hx'
  have vol : Price 0 (Ext.EE.Spot.vol (R.g θ) x) := hr.tested.vol.price θ x hx'
  unfold Radio.spread Ext.EE.raise
  rw [div_eq_mul_inv, ← inv_pow]
  zprice [pi, vol, price_radius hx, k θ x hx]

variable [Cal.ZoomTheory] [ArcTheory] [IntegrationTheory] [GenericTheory] [TimeTheory] [ParcelTheory]

/-- To check an additive target on early-gated density it suffices to
check it on initial packets. -/
lemma intake (hr : R.OK) (hf : RequestForm R v f)
    (P : LabTen → Prop)
    (congr : ∀ {g h}, P g → Echoes h g → P h)
    (add : ∀ {g h}, P g → P h → P (g+h))
    (piece : ∀ {T h}, Shelf 0 T → Boxed R.stage T (h, 0) → Value (v-10*life) h → P h) :
    P (fun θ x => shutter R x • toRes R.g f θ x) := by
  obtain ⟨wag, c, d⟩ := hf.cargo
  obtain ⟨g, hg⟩ := c.receives hr.tested.stage d hf.deck hf.caller.toPerT
  obtain ⟨T, t, lo, top⟩ := top_spec
  -- First division.
  obtain ⟨⟨h, p, e⟩, fee⟩ := (hr.handling t).divide (hg.uncut _ t lo top)
    (fun θ _ => fourth hr hf hg θ) (vertical_lower hr hf)
  have val : Value (v-8*life) h := (Value.mimic (fee v hg.price) e)
  have sg := (lower_sound hr hf).mimic e
  have four (θ x) (hx : x ∈ field) : g θ x = kZ x ^ 4 • h θ x := by
    rw [e _ _ hx]; exact fourth hr hf hg θ hx
  suffices P (R.spread h) by
    apply congr this
    intro θ x hx
    beta_reduce
    rw [← restore hr f θ hx]
    unfold Radio.spread; rw [e _ _ hx]
  rw [← Comb.bulk_all R.σ.ν h]
  refine split_shelves 0 (fun a => R.spread (a.bulk R.σ.ν h)) P
    (fun _ _ => spread_sub ..) add ?_
  intro U sh
  -- Second division (on the new shelf).
  have smooth := (p.smooth hr.tested.stage t).mono gate_sub_sea
  obtain ⟨k, pk, ek⟩ := ((hr.handling sh.ok).divide (recv_slice hg sh.ok)
    (filter_fourth _ R.stage.ν four)
    (vertical_bulk smooth hr.tested.stage.rate _)).1
  have sg' : Sound ((slice U).bulk R.stage.ν h) :=
    ⟨Comb.sym _ _ sg.sym, Comb.invt _ _ sg.invt⟩
  obtain ⟨b, v⟩ := spread_packet hr sh.ok pk (sg'.mimic ek)
    ((val.sliceValue smooth _ sh.ok).mimic ek)
  refine congr (piece sh b v) ?_
  intro θ x hx; unfold Radio.spread; rw [ek _ _ hx]; rfl

end

/-!
## Final screen cutoff and timing window

Rules for chopping an initial packet to the final valve, and for
producing its defect charge in the cabin.

We check the compact properties of this charge. Thus on high packets
we can use the band-preserving repair. On the initial low packet we
descend through cabin settings to the low range after repair. This
completes the initialization.
-/

section

open ZoomCalc Wave Wave.Lab Kin
open scoped Matrix FastAdd

open AxK Kiosk

variable [Request] [Design] [Block]

/-! ### Some cabin geometry -/

lemma srad_k (x) : srad x = krad (ksp x) := by
  rw [srad, ← krad_sq, K.sqrt_sq (krad_nonneg _)]

lemma srad_flip (x) : srad (parity x) = srad x := by
  rw [srad_k, parity, ksp_ktx, krad_neg, ← srad_k]

lemma dr_flip (x) : dr (parity x) = parity (dr x) := by
  rw [dr, dr, srad_flip]
  simp only [parity, ksp_ktx, ktx_zero, smul_neg]

lemma srad_stay {p x y} (h : y ∈ kBall p x) : srad y ∈ kBall p (srad x) := by
  obtain ⟨_, lt, h⟩ := h
  rw [srad_k, srad_k]
  exact ⟨_, lt, Price.krad_sub (fun i => h i.succ)⟩

lemma srad_rot (x z) : srad (rot z x) = srad x := by
  have a (x : KV 4) : ksp x ⬝ᵥ ksp x =
      x 1 * x 1 + x 2 * x 2 + x 3 * x 3 := by rw [dotProduct, Fin.sum_univ_three]; rfl
  simp only [srad, a]
  congr 1
  simp +decide [rot, vec4]
  linear_combination (x 1 ^ 2 + x 2 ^ 2) * z.sin_sq_add_cos_sq

lemma mirror (x) : parityM *ᵥ x = parity x := by
  funext i
  rw [parityM, keta, Matrix.neg_mulVec, Pi.neg_apply, Matrix.mulVec_diagonal]
  cases i using Fin.cases
  · simpa using (show x 0 = parity x 0 from rfl)
  · simp; rfl

lemma parity_smul (c : K) (x) : parity (c • x) = c • parity x := by
  rw [← mirror, Matrix.mulVec_smul, mirror]

lemma even_action {f : Inn} {x} (h : EvenAt f x) (v) :
    f (parity x) *ᵥ parity v = parity (f x *ᵥ v) := by
  have p : parity (parity v) = v := by
    simp only [parity, ktx_zero, ksp_ktx, neg_neg, ktx_ksp]
  rw [h, ← Matrix.mulVec_mulVec, mirror, p, ← Matrix.mulVec_mulVec, mirror]

lemma narrow' {w : ℝ} (hw : 0 < w) : 3 + 6 * mon w < 3.9 := by
  have h : 6 * mon w < 0.9 := by zprice +sign [hw]
  linarith

/-! ### Curtain -/

section
variable {r : K} {w : ℝ}

lemma cut_dark (h : r ≤ 3 + 5.25 * mon w) : cutValve w r = 0 := by
  apply K.smoothTransition.zero_of_nonpos
  suffices (r-3)/mon w ≤ 5.25 by linarith
  rw [div_le_iff₀ (mon_pos _)]; linarith

lemma cut_bright (h : 3 + 5.75 * mon w ≤ r) : cutValve w r = 1 := by
  apply K.smoothTransition.one_of_one_le
  suffices 5.75 ≤ (r-3)/mon w by linarith
  rw [le_div_iff₀ (mon_pos _)]; linarith

lemma cut_d {r : K} (h : difZ (cutValve w) r 1 ≠ 0) :
    3 + 5.2 * mon w < r ∧ r < 3 + 5.8 * mon w := by
  have e {y} (d : High w (y-r)) : |y-r| < 0.05 * mon w := by zprice +sign [d]
  have localize (c : K) (hc : ∀ y, High w (y-r) → cutValve w y = c) : False :=
    h ((difZ_congr (g := fun _ => c) ((eventually_high_nhdsZ w).mono hc) 1).trans
      (difZ_const _ _ _))
  constructor <;> by_contra! b
  · exact localize 0 fun y d => cut_dark (by linarith [(abs_lt.mp (e d)).2])
  · exact localize 1 fun y d => cut_bright (by linarith [(abs_lt.mp (e d)).1])

lemma price_cut (w r) : Price 0 (cutValve w r) := Price.smoothTransition _

variable [ElemTheory]

lemma reg_cut (w) : RegularZ w (cutValve w) Set.univ := by
  let g : K → K := fun r => 2 * ((r - 3) * (mon w)⁻¹) - 10.5
  have hg : RegularZ w g Set.univ :=
    .sub (.mul (.const _) (.mul (.sub .id' (.const _)) (.const _))) (.const _)
  unfold cutValve
  simp only [div_eq_mul_inv]
  refine ⟨hg.lifts.smoothTransition, fun r _ =>
    (hol_smoothTransition (g r)).comp (hg.hol r trivial) ?_⟩
  intro y d
  change High 0 (g y - g r)
  unfold g
  rw [sub_sub_sub_cancel_right, ← mul_sub, ← sub_mul, sub_sub_sub_cancel_right]
  zprice [show High w (y-r) from d]

lemma curtain (N : Panel) : Curtain N (cutValve N.q.width) :=
  ⟨⟨_, reg_cut _⟩, fun _ h => cut_dark (by linarith [mon_pos N.q.width]),
    fun _ h => cut_bright (by linarith [mon_pos N.q.width])⟩

lemma price_cut_d [ArcTheory] (w r) : Price (-w) (difZ (cutValve w) r 1) := by
  simpa using ((reg_cut w).hol r trivial).price_difZ_disc
    (fun _ _ => price_cut _ _) (mem_kBall (x := r)) Price.one

end

/-! ### Static and slow coefficient fields -/

variable [Loom]

section
variable {A A' : Type} [Reps A A'] [Arcs A]

structure Stencil (S : Stage) (f : KV 4 → A) : Prop where
  wide : WideF cycle S.w f
  yaw : YawF S.P.p f
  scan (t) : ScanF t (s 410-life) f

omit [Loom] in
lemma lifts_y {P w} {f : KV 4 → A} (h : WideF P w f)
    {y} (hy : ktx 0 y ∈ cabin) : Lifts (fun u => f (ktx u y)) :=
  (h.reg.lifts.mono (subset_kThick ..)).comp
    (.post (.pair .id (.const _)) (lifts_ktx _)) (fun _ _ => hy)

variable [AddCommGroup A] [Module K A] [Prices A] [Cart A]
  [AddCommGroup A'] [Module ℝ A'] [RepsCart A A']
  {B B' C C' : Type}
  [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B] [Reps B B']
  [AddCommGroup B'] [Module ℝ B'] [RepsCart B B']
  [AddCommGroup C] [Module K C] [Prices C] [Arcs C] [Cart C] [Reps C C']
  [AddCommGroup C'] [Module ℝ C'] [RepsCart C C']

lemma Stencil.apply [TimeTestTheory] {S : Stage} {T : BandSpec}
    {f : KV 4 → A} {g : KV 4 → B}
    (hf : Stencil S f) (hg : CompactF S T g) (ht : T.OK)
    (L : A →ₗ[K] B →ₗ[K] C) :
    CompactF S T (fun x => L (f x) (g x)) := by
  refine ⟨⟨hf.wide.reg.bilinear hg.wide.reg L, ?_, ?_⟩, ?_, ?_⟩
  · intro x hx j hj; beta_reduce; rw [hf.wide.per x hx j hj, hg.wide.per x hx j hj]
  · exact fun t y hy => (hf.wide.scan t y hy).bilinear (hg.wide.scan t y hy) L
  · exact fun x hx => (hf.yaw x hx).bilinear (hg.yaw x hx) L
  · intro y hy
    have h := hg.flick y hy
    have lo : s 410-life < T.l-life := by zprice [ht.narrow, ht.high]
    refine ⟨h.band.slow (lifts_y hg.wide hy) (fun t => hf.scan t y hy) (lifts_y hf.wide hy)
      (lo.le.trans (sub_le_sub ht.span le_rfl)) (fun _ => lo) L, ?_⟩
    intro u hu; rw [h.support u hu, map_zero]

end

variable [Tidy] {R : Radio}

lemma narrow_width (hr : R.OK) : 0 < R.q.width :=
  lt_of_lt_of_le (by zprice []) hr.enabled.worthy.width_lo

section
variable [WidthTheory] (hr : R.OK)

def plain (hr : R.OK) : Plain :=
  ⟨cycle, R.q.width, R.P.p, ∅, div_pos K.pi_pos (mon_pos _), (narrow_width hr).le,
    by zprice [hr.enabled.valid.tier.1], by simp⟩

lemma radius_bulk : (plain hr).Bulk .base 0 srad :=
  ((plain hr).bulk_iff.mp WidthTheory.radius).2 0 zero_mem_delta

lemma dr_bulk : (plain hr).Bulk .base 0 dr :=
  ((plain hr).bulk_iff.mp WidthTheory.radial_form).2 0 zero_mem_delta

include hr

lemma stencil_dr : Stencil R.stage dr :=
  ⟨(dr_bulk hr).wide, (dr_bulk hr).yaw,
    fun _ y _ => .const (dr (ktx 0 y))⟩

lemma stencil_radial {k} (hk : RegularZ R.q.width k Set.univ) :
    Stencil R.stage (fun x => (k (srad x) : K)) := by
  refine ⟨⟨hk.comp (radius_bulk hr).wide.reg (fun _ _ => trivial)
    (fun _ _ _ => srad_stay), (fun _ _ _ _ => rfl),
    (fun _ y _ => .const (k (srad (ktx 0 y))))⟩, ?_,
    fun _ y _ => .const (k (srad (ktx 0 y)))⟩
  intro x _
  simp only [srad_rot]; exact .const _

end

/-! ### Chopping data

`catchment` denotes the amount chopped away, in cabin units.
`bill` is the defect charge.
-/

abbrev gateCut (R : Radio) := cutValve R.q.width

def catchment (R : Radio) (f : LabTen) : Inn :=
  fun x => (1 - gateCut R (srad x)) • innerF ftn R.Q f x

abbrev soaked (R : Radio) (f : LabTen) := (crop (gateCut R) f, (0 : Dials))

variable {T : BandSpec} {f : LabTen} {v : ℝ} {X : Echo.Plan}

section
variable (cfg : Setup R X)
include cfg

lemma catchment_short : ShortF 3.9 (catchment R f) := by
  intro x _ hx
  unfold catchment gateCut
  rw [cut_bright (by linarith [narrow' (narrow_width cfg.radio), mon_pos R.q.width]),
    sub_self, zero_smul]

end

/-! ### Radial transfer and estimates -/

section
omit [Tidy]

omit [Loom] in
lemma srad_disk (x) : rhoDisk x = 2 * srad x := by rw [srad_k]; rfl

lemma lab_radius {Q} (tr : Transfer ftn Q) (x) :
    rhoDisk (toLab ftn Q x) / ftn = srad x := by
  rw [srad_disk, tr.lab_srad]
  have h := (mon_pos life).ne'
  field_simp

lemma lab_field {Q} (tr : Transfer ftn Q) {x} (hx : x ∈ cabin) :
    toLab ftn Q x ∈ field :=
  let e := (tr.lab_mem _).mpr hx
  ⟨e.1, e.2.trans room.le⟩

omit [Loom] in
lemma inner_depth {x} (hx : srad x ≤ 2*ftn) : ExactPrice 0 (kZ x) := by
  rw [kZ_rad, ← show srad x = krad (space x) from srad_k _]
  have s : 0 ≤ srad x := srad_k x ▸ krad_nonneg _
  have h : Price life (srad x) := by zprice +sign [s, hx]
  have d : 1 + srad x ^ 2 ≠ 0 := by positivity
  rw [div_sub_one d, ← sub_sub, show (2:K)-1 = 1 by norm_num]
  zprice [h]

lemma close_cabin {Q} (tr : Transfer ftn Q) {x} (hx : x ∈ field) (h : srad x ≤ 2*ftn) :
    toCabin ftn Q x ∈ cabin :=
  (tr.cabin_mem _).mpr ⟨hx.1, (srad_k x).symm.trans_le h⟩

lemma outer_weak {Q} (tr : Transfer ftn Q) {p : Pair}
    (h : Cost v p) : Weak (v-2*life) (outerB ftn Q p) := by
  refine ⟨?_, fun x => (h.screen x).mono (by zprice [])⟩
  intro θ x hx
  simp only [outerB, outerF]
  split
  next b =>
    have k := h.bulk _ (close_cabin tr hx b)
    zprice [k, tr.cabin_price.1, inner_depth b]
  · exact .zero

end

omit [Loom] [Tidy] in
lemma reverse {C f : KMat 4 4} {a : K} (hc : C.det ≠ 0) (ha : a ≠ 0) (b : K) :
    a⁻¹ • (C * (b • a • (C⁻¹ * f * (C⁻¹)ᵀ)) * Cᵀ) = b • f := by
  have e := Matrix.mul_nonsing_inv C (isUnit_iff_ne_zero.mpr hc)
  simp only [Matrix.mul_smul, Matrix.smul_mul]
  rw [← mul_assoc C, ← mul_assoc C, e, one_mul, mul_assoc, ← Matrix.transpose_mul,
    e, Matrix.transpose_one, mul_one, smul_comm _ b, inv_smul_smul₀ ha]

lemma catchment_eq [BridgeTheory] (cfg : Setup R X)
    (nf : NeatB ftn (f, 0)) :
    Echoes (f - outerF ftn R.Q (catchment R f)) (crop (gateCut R) f) := by
  have tr := cfg.transfer
  intro θ x hx
  simp only [Pi.sub_apply, outerF, crop]
  split
  next h =>
    have hy := close_cabin tr hx h
    have loc := lab_radius tr (toCabin ftn R.Q x)
    rw [tr.lab_cabin] at loc
    have drop : f θ x = f 0 x := nf.neutral θ x ((tr.cabin_mem x).mp hy)
    have d : ftn ^ 2 / 8 * kZ x ^ 2 ≠ 0 := by zprice [inner_depth h]
    have det : (cabinMat R.Q).det ≠ 0 := by rw [tr.cabin_det]; norm_num
    simp only [catchment, innerF, tr.lab_cabin, ← loc, drop]
    rw [reverse det d, sub_smul, one_smul, sub_sub_cancel]
    rfl
  next h =>
    unfold gateCut
    have e : 4 ≤ rhoDisk x / ftn := by
      rw [le_div_iff₀ (mon_pos _), srad_disk]; push Not at h; linarith
    rw [cut_bright, one_smul, sub_zero]
    refine le_trans ?_ e
    linarith [narrow (narrow_width cfg.radio), mon_pos R.q.width]

section
omit [Tidy]

lemma sound_gateCut (R : Radio) (nf : NeatB ftn (f, 0)) : Sound (soaked R f).1 := by
  refine ⟨fun θ x hx => (nf.symm θ x hx).smul _, ?_⟩
  intro θ t y hy
  change gateCut R (rhoDisk _ / ftn) • f θ _ =
    mirDisk * (gateCut R (rhoDisk _ / ftn) • f θ _) * mirDisk
  have e := nf.invt θ t y hy
  dsimp at e
  rw [rho_flip, e, Matrix.mul_smul, Matrix.smul_mul]

lemma value_gateCut (R : Radio) (hf : Value v f) : Value v (soaked R f).1 := by
  intro θ x hx
  exact ((price_cut _ _).smul (hf θ x hx)).mono (by rw [zero_add])

lemma Value.weak (hf : Value v f) : Weak v (f, 0) := ⟨hf, fun _ => Price.zero⟩

end

lemma soaked_box [Solo] [Kiosk.Feedback] [BoxTheory] [BridgeTheory] [ParcelTheory]
    [ElemTheory] [WidthTheory] [TimeTestTheory]
    (cfg : Setup R X) (ht : T.OK)
    (hf : Boxed R.stage T (f, 0)) (k : Value v f) :
    ∃ b, Boxed R.stage T b ∧ Weak v b ∧ SameB ftn b (soaked R f) := by
  have hand := cfg.radio.handling ht
  have c : CompactF R.stage T (catchment R f) :=
    (stencil_radial cfg.radio ((RegularZ.const 1).sub (reg_cut _))).apply
      (hand.innerF hf) ht (LinearMap.lsmul ..)
  have e := catchment_eq cfg hf.neat
  have s := (sound_gateCut R hf.neat).mimic e
  refine ⟨_, ?_, ((value_gateCut R k).mimic e).weak, e, rfl⟩
  refine hand.make ?_ hf.compact s.sym s.invt hf.neat.evenK
  exact Batch.sub (o := none) hf.parcel (hand.outerF c (catchment_short cfg))
    cfg.tested.stage ht

/-! ### The bill -/

variable [Solo]

abbrev bill (R : Radio) := cutDefect R.Q R.state (gateCut R)

lemma bill_at (R : Radio) (f x) :
    bill R f x =
    (2 * difZ (gateCut R) (srad x) 1) •
      (R.station.1 x *ᵥ innerF ftn R.Q f x *ᵥ dr x) := rfl

lemma bill_add (R : Radio) (f g) : bill R (f+g) = bill R f + bill R g := by
  funext x
  rw [Pi.add_apply, bill_at, bill_at, bill_at, innerF_add, Pi.add_apply, Matrix.add_mulVec,
    Matrix.mulVec_add, smul_add]

lemma bill_short (R : Radio) (f) : ShortF (3 + 5.8 * mon R.q.width) (bill R f) := by
  intro x _ h
  have d : difZ (gateCut R) (srad x) 1 = 0 :=
    not_ne_iff.mp fun k => (cut_d k).2.not_ge h
  rw [bill_at, d, mul_zero, zero_smul]

/-- Agreement after cutting away the earlier shutter region propagates
to exact agreement of the defect, even outside. -/
lemma bill_invisible [BridgeTheory] (cfg : Setup R X) {g : LabTen}
    (e : ∀ θ x, x ∈ field → shutter R x = 1 → f θ x = g θ x) :
    SameB ftn (soaked R f) (soaked R g) ∧ bill R f = bill R g := by
  refine ⟨⟨?_, rfl⟩, ?_⟩
  · intro θ x hx
    change cutValve _ (rhoDisk x / ftn) • f θ x = cutValve _ (rhoDisk x / ftn) • g θ x
    by_cases h : 3 + 5.2 * mon R.q.width ≤ rhoDisk x / ftn
    · rw [e θ x hx (early_one h)]
    · rw [cut_dark, zero_smul, zero_smul]
      linarith [mon_pos R.q.width]
  · funext x
    rw [bill_at, bill_at]
    by_cases z : difZ (gateCut R) (srad x) 1 = 0
    · simp [z]
    obtain ⟨lo, hi⟩ := cut_d z
    have hx : x ∈ cabin := by
      constructor <;> linarith [narrow (narrow_width cfg.radio), mon_pos R.q.width]
    have open_ : shutter R (toLab ftn R.Q x) = 1 := by
      apply early_one; rw [lab_radius cfg.transfer]; exact lo.le
    simp only [innerF, e 0 _ (lab_field cfg.transfer hx) open_]

variable [Kiosk.Feedback] [BoxTheory]

namespace Setup

variable (cfg : Setup R X)
include cfg

lemma even [BridgeTheory] : EvenPair R.station :=
  (cfg.cabin.dome cfg.tested.quiet.neat).2

lemma ready : Ready R.panel R.station :=
  ⟨cfg.worthy, cfg.reliable.wide, cfg.tested.quiet.cal⟩

lemma station_stencil : Stencil R.stage R.station.1 :=
  ⟨cfg.reliable.wide.bulk, cfg.tested.yaw.bulk, fun t => (cfg.tested.clear t).scan.bulk⟩

lemma bill_even [BridgeTheory] (nf : NeatB ftn (f, 0)) : EvenV (bill R f) := by
  have k : EvenF (innerF ftn R.Q f) := (cfg.cabin.inward nf).2.bulk
  intro x hx
  rw [bill_at, bill_at, srad_flip, dr_flip, even_action (k x hx),
    even_action (cfg.even.bulk x hx), parity_smul]

variable [WidthTheory] [ElemTheory]

lemma bill_compact [KmanTheory] [TimeTestTheory]
    (ht : T.OK) (hf : Boxed R.stage T (f, 0)) :
    CompactF R.stage T (bill R f) := by
  have k := (cfg.radio.handling ht).innerF hf
  have first := (stencil_dr cfg.radio).apply k ht (Matrix.mulVecBilin K K).flip
  have second := cfg.station_stencil.apply first ht (Matrix.mulVecBilin K K)
  exact (stencil_radial cfg.radio ((RegularZ.const 2).mul
    ((reg_cut _).difZ_self (.const 1)))).apply second ht (LinearMap.lsmul ..)

lemma bill_cost [ArcTheory] (ht : T.OK) (hf : Value v f) :
    CostF (v - 2*life) (bill R f) := by
  have b := (cfg.radio.handling ht).cabin (ht.weighing.size hf.weak)
  intro x hx
  have k : Price (v-T.r) (innerF ftn R.Q f x) := b.bulk x hx
  have d : Price (-R.q.width) (difZ (gateCut R) (srad x) 1) := price_cut_d ..
  have c := cfg.reliable.cost.bulk x hx
  have e := ht.span.trans ht.top
  unfold pitchExp at e
  rw [bill_at]
  zprice [d, k, c, (dr_bulk cfg.radio).cost x hx, cfg.worthy.width_hi, ht.narrow, e]

end Setup

end

/-! ### Repair and dispatch initialization -/

open ZoomCalc Wave Wave.Lab Kin Echo Kiosk
open scoped Matrix FastAdd

variable [Request] [Design] [Block] [Loom]

lemma rates_outer {Q} (tr : Transfer ftn Q) (ν : Phase) {q} {p : Pair}
    (h : ∀ t, Scan t (q-life) p) :
    Rates ν q (outerB ftn Q p) := by
  refine ⟨?_, fun n t => (h t).screen n⟩
  intro θ y hy
  unfold line
  simp only [stamp_apply, outerB, outerF,
    show ∀ t, AxK.srad (ktx t y) = krad y from fun t => by rw [srad_k, ksp_ktx]]
  by_cases b : krad y ≤ 2*ftn
  · simp only [ite_eq_left b]
    let z := (2/ftn) • (Qᵀ *ᵥ y)
    have cabin t : toCabin ftn Q (ktx t y) = ktx (mon (-life)*t) z := by
      rw [tr.toCabin_eq, ktx_zero, ksp_ktx, mon_neg, div_eq_inv_mul]
    have mem : ktx (mon (-life)*0) z ∈ Kin.cabin := by
      rw [← cabin]
      apply close_cabin tr (hy.mem _)
      rwa [srad_k, ksp_ktx]
    have scan : TimeHol (q-life) (fun t => p.1 (ktx t z)) :=
      fun t => (h t).bulk z mem
    let C := cabinMat Q
    let d := kZ (ktx 0 y)
    simp only [show ∀ t, kZ (ktx t y) = d from depths y, cabin]
    have slow := scan.rebase (-life)
    rw [sub_neg_eq_add, sub_add_cancel] at slow
    exact .const_smul (slow.linear ((LinearMap.mulRight K Cᵀ).comp (LinearMap.mulLeft K C))) _
  · simp only [ite_eq_right b]; exact .zero

variable [Tidy] {R : Radio} {X : Plan} {n : ℕ} {T : BandSpec} {v v' : ℝ}

lemma Split.quiet {f} (hf : Hush R X n (v-10*life) f) : Split R X n v f :=
  ⟨f, 0, hf, .zero, by rw [add_zero]; exact .refl ..⟩

variable [Solo] [Feedback]

abbrev reroute (R : Radio) (D : Defect) :=
  outerB ftn R.Q (patch R.panel R.station D)

abbrev route (R : Radio) (f : LabTen) :=
  prepay R.panel R.Q R.state (gateCut R) f

variable [BoxTheory]

namespace Setup
variable (cfg : Setup R X)
include cfg

lemma console [RelayTheory] : Console R.panel R.station :=
  RelayTheory.console cfg.ready

omit [BoxTheory] cfg in
lemma scan_patch {D : Defect} (r : Repair R.panel R.station D)
    {t q} (c : R.Clear t q) (e : -life ≤ q) (u : q ≤ 0) (h : ScanF t q D) :
    Scan t q (patch R.panel R.station D) :=
  r.scan e u ⟨.const _, c.sig.2⟩ c.scan h

variable [HearTheory] [HearReelTheory] [BridgeTheory]

omit [Solo] [Feedback] [BoxTheory] in
lemma hush_outer {p : Pair} (wp : Wide cycle R.q.width p) (cp : Cost v p)
    (yp : Yaw R.P.p p) (scan : ∀ t, Scan t (Hear.scanWidth X t) p)
    (slow : ∀ t, Scan t (base n-life) p)
    (short : ShortF 3.9 p.1) (np : NeatB ftn (outerB ftn R.Q p)) :
    Hush R X n (v-2*life) (outerB ftn R.Q p) := by
  have yp : Yaw X.p p := by rw [cfg.refines.tier]; exact yp
  have h : (desk R X).CabinOK v p.1 :=
    ⟨wp.bulk, cp.bulk, yp.bulk, fun t => (scan t).bulk⟩
  exact Hush.make cfg np (rates_outer cfg.transfer _ slow)
    (h.outerF cfg.valid short)
    (cfg.valid.knows_cabin_iff.mpr ⟨wp.screen,
      fun x => (cp.screen x).mono (by zprice []), yp.screen, fun t => (scan t).screen⟩)

variable [ParcelTheory] [XferTheory]

lemma packet {f : Burden} (sh : Shelf n T)
    (bf : Boxed R.stage T f) (wf : Weak v f) :
    Split R X n v f := by
  by_cases hi : T.lower
  · have h : Hash R n v f := .packet
      ⟨cfg.radio, sh.ok, bf, sh.ok.weighing.size wf⟩ sh.toReserve hi
    exact ⟨_, _, Hush.zero cfg, h, by rw [zero_add]; exact .refl ..⟩
  · exact .quiet ((cfg.hush sh (Bool.eq_false_iff.mpr hi) bf wf).mono (by zprice []))

variable [RelayTheory]

lemma patch_split (sh : Shelf n T) {D : Defect}
    (wd : Wanted R.panel D) (cd : CompactF R.stage T D) (ed : EvenV D)
    (price : CostF v D) (lower : v' ≤ v-postage-2*life) :
    Split R X n v' (reroute R D) := by
  let p := patch R.panel R.station D
  have r := cfg.console.repair wd
  have cp := r.cost price
  have short : ShortF 3.9 p.1 :=
    fun x hx e => r.short x hx ((narrow' (narrow_width cfg.radio)).le.trans e)
  have np : NeatB ftn (reroute R D) :=
    cfg.cabin.outward r.wide.neat (r.even cfg.even ed) short (by norm_num)
  by_cases high : T.lower
  · obtain ⟨f, g⟩ := (cfg.radio.service sh.ok high).patch wd cd
    exact cfg.packet sh ⟨(cfg.radio.handling sh.ok).outerF f short, g, np⟩
      ((outer_weak cfg.transfer cp).mono lower)
  have low := Bool.eq_false_iff.mpr high
  have yaw := r.yaw (by zprice [cfg.enable.valid.tier.1]) cfg.tested.yaw cd.yaw
  have scan (t) := scan_patch r (cfg.clear t) (cfg.scan_lb t)
    (cfg.valid.scanWidth_nonpos t)
    (fun y hy => cfg.scan_of_flick sh.ok (sh.low_bound low) (cd.flick y hy) t)
  have slow (t) : Scan t (base n-life) p := by
    refine scan_patch r (clear_mono (cfg.tested.clear t) (by zprice [base_min n]))
      (by zprice [base_min n]) ?_ ?_
    · have e := base_lt n; unfold pitchExp at e; zprice [e]
    · rw [← sh.bottom low]
      exact fun y hy => (cd.flick y hy).band.hol t
  exact .quiet ((cfg.hush_outer r.wide cp yaw scan slow short np).mono (by zprice [lower]))

end Setup

/-- The additive target on the density. -/
structure ReceivedOK (R : Radio) (X : Plan) (v : ℝ) (f : LabTen) : Prop where
  wanted : Wanted R.panel (bill R f)
  cost : CostF (v-s 810) (bill R f)
  split : Split R X 0 (v-s 812) (route R f)

variable [BridgeTheory]

namespace Setup

variable (cfg : Setup R X)
include cfg

omit [BoxTheory] in
lemma received_invisible {f g}
    (h : ReceivedOK R X v f)
    (e : ∀ θ x, x ∈ field → shutter R x = 1 → f θ x = g θ x) :
    ReceivedOK R X v g := by
  obtain ⟨p, b⟩ := bill_invisible cfg e
  have q : SameB ftn (route R f) (route R g) := by
    change SameB _ (_ + reroute R (bill R f)) (_ + reroute R (bill R g))
    rw [b]; exact p.add (.refl ..)
  exact ⟨b ▸ h.wanted, b ▸ h.cost, h.split.replace q⟩

variable [RelayTheory]

lemma reroute_add {d e} (hd : Wanted R.panel d) (he : Wanted R.panel e) :
    SameB ftn (reroute R d + reroute R e) (reroute R (d+e)) := by
  unfold reroute; rw [← outerB_add]
  exact (cfg.cabin.outer_congr (cfg.console.patch_add hd he)).symm

variable [HearTheory]

lemma received_add {f g}
    (hf : ReceivedOK R X v f) (hg : ReceivedOK R X v g) :
    ReceivedOK R X v (f+g) := by
  constructor
  · refine ⟨hf.wanted.present, ?_, bill_short R _⟩
    rw [bill_add]
    have h := hf.wanted.wide
    have k := hg.wanted.wide
    exact ⟨h.reg.add k.reg,
      fun _ hx j hj => congrArg₂ (· + ·) (h.per _ hx j hj) (k.per _ hx j hj),
      fun t y hy => (h.scan t y hy).add (k.scan t y hy)⟩
  · rw [bill_add]; exact fun x hx => (hf.cost x hx).add (hg.cost x hx)
  · apply (hf.split.add hg.split).replace
    have a : soaked R (f+g) = soaked R f + soaked R g := by
      refine Prod.ext (funext fun _ => funext fun _ => smul_add ..) (add_zero (0:Dials)).symm
    change SameB _ (soaked R f + reroute R _ + (soaked R g + reroute R _))
      (soaked R (f+g) + reroute R (bill R (f+g)))
    rw [a, bill_add, add_add_add_comm]
    exact (SameB.refl ..).add (cfg.reroute_add hf.wanted hg.wanted)

variable [ParcelTheory] [XferTheory] [HearReelTheory]
  [WidthTheory] [TimeTestTheory] [ArcTheory] [ElemTheory] [KmanTheory]

lemma received_piece {f} (sh : Shelf 0 T)
    (hf : Boxed R.stage T (f, 0)) (k : Value (v-10*life) f) : ReceivedOK R X v f := by
  have c := cfg.bill_compact sh.ok hf
  have wd : Wanted R.panel (bill R f) := ⟨by nofun, c.wide, bill_short R _⟩
  have fee : CostF (v-s 810) (bill R f) :=
    fun x hx => (cfg.bill_cost sh.ok k x hx).mono (by zprice [])
  refine ⟨wd, fee, ?_⟩
  obtain ⟨b, p, a, e⟩ := soaked_box cfg sh.ok hf k
  exact ((cfg.packet sh p (a.mono (by zprice []))).replace e).add
    (cfg.patch_split sh wd c (cfg.bill_even hf.neat) fee (by zprice []))

variable [Cal.ZoomTheory] [IntegrationTheory] [GenericTheory] [TimeTheory]

lemma received {f} (hf : RequestForm R v f) : ReceivedOK R X v (toRes R.g f) := by
  have h := intake cfg.radio hf (ReceivedOK R X v)
    (fun p e => cfg.received_invisible p (fun θ x hx _ => (e θ x hx).symm))
    cfg.received_add cfg.received_piece
  exact cfg.received_invisible h (fun θ x _ e => by rw [e, one_smul])

end Setup

abbrev mandate (R : Radio) (f : LabTen) :=
  Mandate R.panel R.σ R.Q R.state (gateCut R) (toRes R.g f)

namespace Setup

variable (cfg : Setup R X)
include cfg

omit [BridgeTheory] in
lemma mandate_ok [ElemTheory]
    {f} (hf : RequestForm R v f)
    (k : ReceivedOK R X v (toRes R.g f)) : mandate R f := by
  refine ⟨cfg.tested.quiet.toInside, k.wanted.present, curtain _, hf.smooth,
    res_symm cfg.radio hf, res_deck cfg.radio hf, res_invt cfg.radio hf,
    ?_, hf.div, res_wall _ _, hf.phase, k.wanted.wide⟩
  intro θ x hx
  have e := cfg.tested.quiet.neat.neutral θ x
    ⟨(buffer_above R.q.width).le.trans hx.1, hx.2⟩
  change R.g θ x = R.g 0 x at e
  change toRes R.g f _ _ = _
  obtain ⟨_, c, d⟩ := hf.cargo
  have n := c.neutral cfg.tested.stage d hf.deck hf.caller.toPerT
  rw [toRes, toRes, Ext.EE.Spot.vol, Ext.EE.Spot.vol, e, n θ x hx]

variable [ArcTheory] [Cal.ZoomTheory] [ElemTheory] [IntegrationTheory] [GenericTheory]
  [KBridgeTheory] [KmanTheory] [KShellTheory] [TimeTheory] [TimeTestTheory]
  [HearTheory] [HearReelTheory] [WidthTheory] [BraceTheory] [RelayTheory] [CollarTheory]
  [ParcelTheory] [XferTheory] [Portal] [PayloadTheory] [ForceTheory] [Shuttle]

/-- The mandate and cost certification and the whole series for the
pulse problem. The remaining work is limit passage and low solution. -/
theorem dispatch {f} (hf : RequestForm R v f) :
    mandate R f ∧ CostF (v-s 810) (bill R (toRes R.g f)) ∧
    Warrant R (-route R (toRes R.g f)) ∧
    Nonempty (Series R X (v-s 812) (-route R (toRes R.g f))) := by
  have h := cfg.received hf
  have m := cfg.mandate_ok hf h
  have k := prepaid m
  have w : Warrant R (route R (toRes R.g f)) := ⟨k.neat, k.aligned⟩
  have w := cfg.negate w
  exact ⟨m, h.cost, w, iterate reliable_post w h.split.neg⟩

end Setup

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Pulse.Telegraph
