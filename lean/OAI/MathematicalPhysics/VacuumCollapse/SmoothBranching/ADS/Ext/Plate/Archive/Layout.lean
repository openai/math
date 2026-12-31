module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Plate.Archive.Slots
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationAPI

/-!
# Spatial layout in the optical plate archive

Assembly of background fields, masks and the patchwork into a
reference energy and mixed phase. Developing the conditions needed
to recover them exactly when checkpointing; in particular tracking
axial symmetry during renewal. See `Palette`, `Reservoir`, `Caption`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Plate.Archive

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc Ultra

/-!
## Algebra on the background fields

Single moment of the iteration: spacetime kernels of degree 1
(`Panel`) and 0 (`Shade`). All with two frequencies, resolving
temporal and axial symmetry (the latter may be continuous).
-/

section

variable [Zoom]

structure Panel (w : ℝ) (ν m : K) (f : Fn K) : Prop where
  regular : Regular w f
  time : Time ν f
  spin : Spin m f

structure Shade (w : ℝ) (ν m : K) (f : Fn K) : Prop where
  regular : Regular0 w f
  time : Time ν f
  spin : Spin m f

/-- A shade costing no additional width to attach. -/
structure Cut (w : ℝ) (ν m : K) (f : Fn K) : Prop extends Shade w ν m f where
  cheap : Paid 0 f

variable {w w' : ℝ} {ν m : K} {f g : Fn K}

theorem Panel.mono (h : Panel w ν m f) (e : w ≤ w') : Panel w' ν m f :=
  { h with regular := h.regular.mono e }

theorem Shade.mono (h : Shade w ν m f) (e : w ≤ w') : Shade w' ν m f :=
  { h with regular := h.regular.mono e }

theorem Cut.mono (h : Cut w ν m f) (e : w ≤ w') : Cut w' ν m f :=
  ⟨h.toShade.mono e, h.cheap⟩

namespace Panel

theorem axial (h : Panel w ν 0 f) {z} (hz : z ∈ slit) : AxialAt f z :=
  fun θ => h.spin θ (by simp [Turn]) z hz

theorem weaken (h : Panel w ν 0 f) (m : K) : Panel w ν m f :=
  ⟨h.regular, h.time, fun _ _ _ hz => h.axial hz _⟩

theorem add (h : Panel w ν m f) (i : Panel w ν m g) : Panel w ν m (f+g) :=
  ⟨h.regular.add i.regular,
    fun _ u _ b => congrArg₂ (·+·) (h.time _ u _ b) (i.time _ u _ b),
    fun _ u _ b => congrArg₂ (·+·) (h.spin _ u _ b) (i.spin _ u _ b)⟩

theorem sub (h : Panel w ν m f) (i : Panel w ν m g) : Panel w ν m (f-g) :=
  ⟨h.regular.sub i.regular,
    fun _ u _ b => congrArg₂ (·-·) (h.time _ u _ b) (i.time _ u _ b),
    fun _ u _ b => congrArg₂ (·-·) (h.spin _ u _ b) (i.spin _ u _ b)⟩

theorem mul_of_paid (h : Panel w ν m f) (i : Shade w ν m g) (p : Paid (-w) (g*f)) :
    Panel w ν m (g*f) :=
  ⟨h.regular.mask i.regular p,
    fun _ u _ b => congrArg₂ (·*·) (i.time _ u _ b) (h.time _ u _ b),
    fun _ u _ b => congrArg₂ (·*·) (i.spin _ u _ b) (h.spin _ u _ b)⟩

theorem cut (h : Panel w ν m f) (i : Cut w ν m g) : Panel w ν m (g*f) :=
  h.mul_of_paid i.toShade (fun z b => zero_add (-w) ▸ (i.cheap z b).mul (h.regular.paid z b))

theorem mul (h : Panel w ν m f) (i : Shade w' ν m g) : Panel (w+w') ν m (g*f) := by
  refine (h.mono (le_add_of_nonneg_right i.regular.nonneg)).mul_of_paid
    (i.mono (le_add_of_nonneg_left h.regular.nonneg)) ?_
  intro z b
  rw [neg_add_rev]
  exact (i.regular.paid z b).mul (h.regular.paid z b)

end Panel

namespace Cut

/-- Build by composition; the holomorphic estimate for the
transition itself is supplied separately. -/
theorem rise (nn : 0 ≤ w) (lifts : LiftsOn f band) (conic : Conic0 f)
    (time : Time ν f) (spin : Spin m f)
    (hol : ∀ z ∈ band, Hol (K.smoothTransition ∘ f) (disc w z)) :
    Cut w ν m (K.smoothTransition ∘ f) := by
  have p : Paid 0 (K.smoothTransition ∘ f) := fun _ _ => Price.smoothTransition _
  exact ⟨⟨⟨nn, fun hz _ hr => congrArg K.smoothTransition (conic hz hr), hol,
    lifts.smoothTransition,
    p.mono (neg_nonpos.mpr nn)⟩,
    fun _ t _ hz => congrArg K.smoothTransition (time _ t _ hz),
    fun _ t _ hz => congrArg K.smoothTransition (spin _ t _ hz)⟩, p⟩

theorem mul (h : Cut w ν m f) (i : Cut w ν m g) : Cut w ν m (f*g) := by
  have p : Paid 0 (f*g) := fun _ b =>
    zero_add (0:ℝ) ▸ (h.cheap _ b).mul (i.cheap _ b)
  exact ⟨⟨⟨h.regular.nonneg,
    fun b _ t => congrArg₂ (·*·) (h.regular.conic b t) (i.regular.conic b t),
    fun _ b => (h.regular.hol _ b).mul (i.regular.hol _ b),
    h.regular.lifts.mul i.regular.lifts, p.mono (neg_nonpos.mpr h.regular.nonneg)⟩,
    fun _ t _ b => congrArg₂ (·*·) (h.time _ t _ b) (i.time _ t _ b),
    fun _ t _ b => congrArg₂ (·*·) (h.spin _ t _ b) (i.spin _ t _ b)⟩, p⟩

end Cut

theorem Shade.flags_cut [ArcTheory] [ElemTheory] (h : Shade w ν m f) :
    Cut (2*w) ν m (flags f) := by
  have nn := h.regular.nonneg
  let F : K → K := fun t => 2*t-1
  refine Cut.rise (f := F ∘ f) (mul_nonneg zero_le_two nn)
    (((LiftsOn.const _).mul h.regular.lifts).sub (.const _))
    (fun hz _ ht => congrArg F (h.regular.conic hz ht))
    (fun _ t _ b => congrArg F (h.time _ t _ b))
    (fun _ t _ b => congrArg F (h.spin _ t _ b)) ?_
  intro z hz
  have a := h.regular.hol z hz
  have e : w ≤ 2*w := by linarith only [nn]
  refine (hol_smoothTransition (F (f z))).comp
    (((Hol.const _).mul (a.mono (disc_anti e))).sub (.const _)) ?_
  intro y hy
  have d := (Price.ofNat 2).mul_high (a.high_sub_disc
    (fun _ b => h.regular.paid _ (disc_subset_band hz nn b))
    (disc_anti e hy) mem_disc_self (mem_disc.mp hy))
  rw [show 0+(-w+2*w-w) = 0 by ring] at d
  change 2*f y - 1 ∈ disc 0 (2*f z - 1)
  rwa [mem_disc, sub_sub_sub_cancel_right, ← mul_sub]

variable [Request] [Design] [Forecast]
  {a : Hall K} {y : Slip}

theorem Shade.marker (h : Shade w y.time.inherited a.mz f) : Marker w a y f :=
  ⟨h.regular, h.time, h.spin⟩

theorem shade_marker (h : Marker w a y f) : Shade w y.time.inherited a.mz f :=
  ⟨h.regular, h.time, h.spin⟩

end

/-!
## Borders and plateaus of the masks

Here we treat the masks as step functions, with a little transition
region between zero and one. In particular we use the yearly increase
in X to get strict inequalities in the right direction when comparing
the transitions in adjacent years.
-/

section

variable [Zoom]

theorem flags_off {f : Fn K} {z} (h : f z ≤ 1/5) : flags f z = 0 :=
  K.smoothTransition.zero_of_nonpos (show 2 * f z - 1 ≤ 0 by linarith only [h])

theorem flags_on {f : Fn K} {z} (h : f z = 1) : flags f z = 1 :=
  K.smoothTransition.one_of_one_le (show 1 ≤ 2 * f z - 1 by rw [h]; norm_num)

variable {a : Hall K} {X : K} {z : Pt K}

theorem rim_off (p : 0 < X) (h : radius X ≤ Hall.radius z.1) : rim X z = 0 :=
  K.smoothTransition.zero_of_nonpos
    (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) p.le)

theorem lip_off (p : 0 < X) (h : a.R z.1 ≤ line X) : lip a X z = 0 :=
  K.smoothTransition.zero_of_nonpos
    (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) p.le)

theorem rim_on (p : 0 < X) (h : Hall.radius z.1 ≤ 6 - 2*X⁻¹) : rim X z = 1 :=
  K.smoothTransition.one_of_one_le (show 1 ≤ (radius X - Hall.radius z.1) * X by
    rw [← div_le_iff₀ p, one_div, radius]
    linarith only [h])

theorem lip_on (p : 0 < X) (h : seam X ≤ a.R z.1) : lip a X z = 1 :=
  K.smoothTransition.one_of_one_le (show 1 ≤ (a.R z.1 - line X) * X by
    rw [← div_le_iff₀ p, one_div, line]
    rw [seam, div_eq_mul_inv 2] at h
    linarith only [h])

theorem hem_pos (p : 0 < X) : 0 < hem X :=
  inv_pos.mpr (pow_pos p _)

theorem notch_off (p : 0 < X) (h : |a.level z.1| ≤ 200 * hem X) :
    notch a X z = 0 := by
  apply K.smoothTransition.zero_of_nonpos
  rw [sub_nonpos, sq_le_sq, abs_div, abs_of_pos (hem_pos p),
    abs_of_pos (by norm_num : (0:K) < 200)]
  exact (div_le_iff₀ (hem_pos p)).mpr h

theorem notch_on (p : 0 < X) (h : 10^7 * hem X ≤ |a.level z.1|) :
    notch a X z = 1 := by
  apply K.smoothTransition.one_of_one_le
  rw [le_sub_iff_add_le]
  apply le_trans (by norm_num : (1:K) + 200^2 ≤ (10^7)^2)
  rw [sq_le_sq, abs_div, abs_of_pos (hem_pos p), abs_of_pos (by norm_num : (0:K)<10^7)]
  exact (le_div_iff₀ (hem_pos p)).mpr h

theorem mix_confined (p : 0 < X) (u : Grounds K) : Confined X (mix a X u) := by
  intro z _ h
  simp only [mix, phaseMask, Pi.mul_apply, rim_off p h.le, mul_zero, zero_mul]

theorem mix_near (p : 0 < X) (u : Grounds K) : OnNear a (200 * hem X) (mix a X u) := by
  intro z _ h
  simp only [mix, phaseMask, Pi.mul_apply, notch_off p h, mul_zero, zero_mul]

theorem mix_zero (u : Grounds K) (h : u.far z ≤ 1/5) : mix a X u z = 0 := by
  simp only [mix, phaseMask, Pi.mul_apply, flags_off h, zero_mul]

theorem base_taper {u : Grounds K} (p : 0 < X)
    (h : a.R z.1 ≤ line X ∨ u.sky z ≤ 1/5) :
    base a X u z = u.axis z := by
  simp only [base, highMask, Pi.add_apply, Pi.mul_apply]
  rcases h with h|h
  · rw [lip_off p h, zero_mul, zero_mul, add_zero]
  · rw [flags_off h, mul_zero, zero_mul, add_zero]

theorem base_whole {u : Grounds K} (p : 0 < X)
    (h : u.graph z = u.axis z ∨ seam X ≤ a.R z.1 ∧ u.sky z = 1) :
    base a X u z = u.graph z := by
  simp only [base, highMask, Pi.add_apply, Pi.mul_apply, Pi.sub_apply]
  rcases h with h|⟨h, i⟩
  · rw [h, sub_self, mul_zero, add_zero]
  · rw [lip_on p h, flags_on i, one_mul, one_mul, add_sub_cancel]

variable [Request] [Design] [Forecast] [Block] [Rules] {d d' : Date} {y y' : Slip}

/-- The stored phase survives all three masks. -/
theorem Advance.phase (p : Advance d d' a y y') (u : Grounds K)
    (c : Confined y.X u.phase) (n : OnNear a (10^7 * hem y'.X) u.phase)
    (f : ∀ z ∈ slit, u.far z ≠ 1 → u.phase z = 0) :
    Set.EqOn (mix a y'.X u) u.phase slit := by
  intro z hz
  simp only [mix, phaseMask, Pi.mul_apply]
  by_cases h : u.phase z = 0
  · rw [h, mul_zero]
  have l := lt_of_not_ge (fun e => h (n z hz e))
  have r : Hall.radius z.1 ≤ radius y.X := le_of_not_gt (fun e => h (c z hz e))
  have b := r.trans (sub_le_sub_left p.double.le _)
  have m : u.far z = 1 := of_not_not (fun e => h (f z hz e))
  rw [notch_on p.second.pos l.le, rim_on p.second.pos b, flags_on m, one_mul, one_mul, one_mul]

end

/-!
## Decoded background, dressing the patchwork

We prove the assembly properties of the decoded plate from the
regularity and symmetry of its supporting fields, the mask
plateaus, and a width hypothesis on the masks.
-/

section

variable [Zoom]

structure Shelf (w : ℝ) (ν m : K) (u : Grounds K) : Prop where
  far : Shade w ν m u.far
  sky : Shade w ν m u.sky
  phase : Panel w ν m u.phase
  graph : Panel w ν m u.graph
  axis : Panel w ν 0 u.axis

theorem Shelf.mono {w w' : ℝ} {ν m : K} {u : Grounds K} (h : Shelf w ν m u)
    (e : w ≤ w') : Shelf w' ν m u :=
  ⟨h.far.mono e, h.sky.mono e, h.phase.mono e, h.graph.mono e, h.axis.mono e⟩

variable [Request] [Design] [Forecast]

abbrev Paint (a : Hall K) (y : Slip) (w : ℝ) := Panel w y.time.inherited a.mz

/-- Regularity of the masks themselves. -/
structure Masks (a : Hall K) (y : Slip) : Prop where
  rim : Cut (gauge y) y.time.inherited a.mz (rim y.X)
  lip : Cut (gauge y) y.time.inherited a.mz (lip a y.X)
  notch : Cut (gauge y) y.time.inherited a.mz (notch a y.X)

private theorem up (y : Slip) : gauge y ≤ 2*gauge y := by
  linarith only [gauge_nn y]

abbrev Palette (a : Hall K) (y : Slip) := Shelf (gauge y) y.time.inherited a.mz

variable {a : Hall K} {y : Slip} {u : Grounds K} {g : Graft K}

namespace Palette
variable (h : Palette a y u)
include h

section
variable [ArcTheory] [ElemTheory]

theorem phase_panel (ms : Masks a y) : Paint a y (2*gauge y) (mix a y.X u) :=
  (h.phase.mono (up y)).cut (h.far.flags_cut.mul ((ms.rim.mul ms.notch).mono (up y)))

theorem base_panel (ms : Masks a y) : Paint a y (2*gauge y) (base a y.X u) :=
  let ax := h.axis.weaken a.mz
  (ax.mono (up y)).add (((h.graph.sub ax).mono (up y)).cut
    ((ms.lip.mono (up y)).mul h.sky.flags_cut))

variable [Block]

theorem graph_panel (ms : Masks a y) (m : Mosaic a y g) :
    Paint a y (3*gauge y) (plate a y.X u g).H := by
  change Paint _ _ _ (g.H + (1 - g.cover)*base a y.X u)
  rw [sub_mul, one_mul, show 3*gauge y = 2*gauge y + gauge y by ring]
  have p : Paint a y (gauge y) g.H := ⟨m.graph, m.time_H, m.spin_H⟩
  have b := h.base_panel ms
  have e := le_add_of_nonneg_right (a := 2*gauge y) (gauge_nn y)
  exact (p.mono ((up y).trans e)).add ((b.mono e).sub
    (b.mul ⟨m.cover, m.time_cover, fun _ _ _ hz => m.axial _ hz _⟩))

end

theorem base_axial_taper (pos : 0 < y.X) {z} (hz : z ∈ slit)
    (taper : ∀ θ, a.R z.1 ≤ line y.X ∨ u.sky (rot θ z) ≤ 1/5) :
    AxialAt (base a y.X u) z := by
  intro θ
  have t := taper θ
  have t0 := taper 0
  rw [rot_zero] at t0
  rw [base_taper pos t0, base_taper pos, h.axis.axial hz θ]
  rwa [R_rot]

theorem base_axial (pos : 0 < y.X) {z} (hz : z ∈ slit)
    (l : a.R z.1 ≤ line y.X) : AxialAt (base a y.X u) z :=
  h.base_axial_taper pos hz (fun _ => Or.inl l)

variable [Block] [Rules] {d : Date} {S : Hy (Set Stamp)}

theorem keep (s : Shard d a y S g) (p : 0 < y.X) :
    Keep d a y S g (line y.X) (base a y.X u) (plate a y.X u g).H :=
  ⟨s, fun _ _ => rfl, fun _ hz l _ => h.base_axial p hz l⟩

end Palette

variable [Block]

theorem no_zone {z : Pt K} (r : 9/100 ≤ a.R z.1) : ¬ Zone a y.X z.1 := by
  intro k
  have e := r.trans k.1.2
  norm_num at e

theorem Palette.tag [Rules] {d : Date} {S : Hy (Set Stamp)}
    (h : Palette a y u) (s : Shard d a y S g) (p : 0 < y.X)
    (w : gauge y ≤ width y 94) : Tagged a y (plate a y.X u g) u.far u.sky where
  far_marker := (h.far.mono w).marker
  sky_marker := (h.sky.mono w).marker
  far_zero _ _ := mix_zero u
  sky_axial z hz r _ t := by
    intro θ
    have k := h.keep s p
    rw [← k.off hz (no_zone r),
      ← k.off (slit_rot hz θ) (no_zone (by rwa [R_rot]))]
    exact h.base_axial_taper p hz (fun v => Or.inr (t v)) θ

end

/-!
## Restoring axial symmetry

Any regular background graph can be averaged over angles, preserving the
width through arc integration, and time translations. Even if the
dependence on angle gets very rapid somewhere due to unbounded position,
nothing here needs a joint width in the angle.
-/

section

variable [Zoom]

theorem rot_sub (θ : K) (x y : Pt K) :
    rot θ (x - y) = rot θ x - rot θ y := by
  have t := Reads.rep θ
  have a := Reads.rep x
  have b := Reads.rep y
  exact ((rot_read t (a.sub b)).congr
    (.of_forall (show rotR _ _ = _ from (rotLinear _).map_sub _ _))).uniq
    ((rot_read t a).sub (rot_read t b))

theorem rot_maps (θ : K) (z : Pt K) (w : ℝ) :
    Set.MapsTo (rot θ) (disc w z) (disc w (rot θ z)) := by
  intro x hx
  rw [mem_disc, ← rot_sub]
  obtain ⟨q, hq, h⟩ := mem_disc.mp hx
  refine ⟨q, hq, ?_, rot_price h.snd θ⟩
  have c := Price.cos θ
  have s := Price.sin θ
  intro i
  fin_cases i
  · exact h.fst 0
  · simpa only [zero_add] using! (c.mul (h.fst 1)).sub (s.mul (h.fst 2))
  · simpa only [zero_add] using! (s.mul (h.fst 1)).add (c.mul (h.fst 2))
  · exact h.fst 3

theorem arc_rot (θ : K) {g : K → Pt K} (h : Arc g) : Arc (fun t => rot θ (g t)) := by
  have c := Arc.const (K.cos θ)
  have s := Arc.const (K.sin θ)
  constructor
  · intro i
    fin_cases i
    · exact h.fst.apply 0
    · exact (c.mul (h.fst.apply 1)).sub (s.mul (h.fst.apply 2))
    · exact (s.mul (h.fst.apply 1)).add (c.mul (h.fst.apply 2))
    · exact h.fst.apply 3
  · intro i
    fin_cases i
    · exact (c.mul (h.snd.apply 0)).sub (s.mul (h.snd.apply 1))
    · exact (s.mul (h.snd.apply 0)).add (c.mul (h.snd.apply 1))
    · exact h.snd.apply 2

theorem rot_int (z : Pt K) {t : K} (ht : IntK t) : rot (t*(2*K.pi)) z = z := by
  obtain ⟨i, r⟩ := ht
  have u := Reads.rep z
  refine (rot_read (r.mul ((Reads.ofNat 2).mul .pi_const)) u).uniq (u.congr (.of_forall ?_))
  intro j
  have e (p : V 4) : Ax.rot (i*(2*Real.pi)) p = Ax.rot 0 p := by
    simp only [Ax.rot]
    rw [← zero_add ((i:ℝ)*_), Real.sin_add_int_mul_two_pi, Real.cos_add_int_mul_two_pi]
  simpa only [rotR, e] using (rotR_zero (rep z)).symm

/-- Projection to an axial field. -/
def avg (f : Fn K) : Fn K :=
  fun z => integralZ unitZ fun t => f (rot (t*(2*K.pi)) z)

variable {w : ℝ} {f : Fn K}

theorem avg_of_axial {z} (h : AxialAt f z) : avg f z = f z := by
  unfold AxialAt at h
  simp only [avg, h, integralZ_const, unitZ_mass, one_smul]

theorem avg_conic (h : Conic f) : Conic (avg f) := by
  intro z hz r hr
  rw [← smul_eq_mul]
  simp only [avg]
  rw [← integralZ_smul]
  exact congrArg _ (funext fun t => by rw [rot_zoom, h (slit_rot hz _) hr]; rfl)

theorem avg_time {ν} (h : Time ν f) : Time ν (avg f) := by
  intro t ht z hz
  simp only [avg]
  exact congrArg _ (funext fun u => by rw [rot_shift, h t ht _ (slit_rot hz _)])

private theorem orbit_lifts (h : Regular w f) {z} (hz : z ∈ band) :
    Lifts (fun t => f (rot (t*(2*K.pi)) z)) := by
  apply h.lifts.comp _ (fun _ _ => rot_band hz _)
  refine ⟨fun t => rotR (t*(2*Real.pi)) (rep z), fun _ _ _ r =>
    rot_read (r.mul ((Reads.ofNat 2).mul .pi_const)) (.rep z)⟩

variable [IntegrationTheory]

theorem avg_axial (h : Regular w f) {z} (hz : z ∈ slit) : AxialAt (avg f) z := by
  intro θ
  refine cone_induction (p := fun z => avg f (rot θ z) = avg f z) ?_ ?_ hz
  · intro x hx
    refine Eq.trans ?_ (unitZ_translate (θ/(2*K.pi)) ?_ (orbit_lifts h hx))
    · simp only [avg]
      apply congrArg _
      funext t
      rw [← rot_add, add_mul, div_mul_cancel₀ _ (mul_pos zero_lt_two K.pi_pos).ne']
    · intro t i hi
      dsimp only
      have u : IntK i := hi ()
      rw [add_mul, rot_add, rot_int x u]
  · intro x hx r hr e
    have c : Conic (avg f) := avg_conic h.conic
    have n := band_subset_slit hx
    rw [rot_zoom, c (slit_rot n θ) hr, c n hr, e]

theorem avg_regular [GenericAPI.FubiniTheory] [GenericAPI.BoundTheory]
    (h : Regular w f) : Regular w (avg f) where
  nonneg := h.nonneg
  conic := avg_conic h.conic
  hol z hz := by
    intro g hg m
    apply arc_integralZ_finite
    · intro t _
      exact h.hol _ (rot_band hz _) (arc_rot _ hg) (fun _ r => rot_maps _ _ _ (m r))
    · intro _ ht
      exact (orbit_lifts h (disc_subset_band hz h.nonneg (m ht))).mono (Set.subset_univ _)
  lifts := by
    apply LiftsOn.integralZ_finite
    apply h.lifts.comp _ (fun _ r => rot_band r.1 _)
    refine ⟨fun x => rotR (x.2*(2*Real.pi)) x.1, fun _ _ _ r =>
      rot_read (r.snd.mul ((Reads.ofNat 2).mul .pi_const)) r.fst⟩
  paid z hz := by
    rw [← zero_add (-w)]
    exact price_integralZ_finite (by rw [unitZ_mass]; exact Price.one)
      ((orbit_lifts h hz).mono (Set.subset_univ _)) (fun _ _ => h.paid _ (rot_band hz _))

end

/-!
## Residual and the outgoing shelf

Besides the plate itself we maintain enough data to prepare the next
archive. The key quantity for this is the **residual** (background
minus actual reference energy). At a regular ingress it is determined
from the patches and background and has good width and periodicity.
In a start-up it is identically zero, even if a patch is being made,
so we have the same properties. At the outgoing end we simply add
the residual back into the new graph, which by `Keep.advance`
gives a good background energy.

Here we also prepare all components of a new `Shelf` and prove exact
restoration at plate level (recovering even through the masks).
-/

section

variable [Request] [Design] [Forecast] [Block] [Zoom] [Rules]

def Reservoir (d : Date) (a : Hall K) (y : Slip) (H : Fn K) : Prop :=
  ∃ S : Hy (Set Stamp), ∃ g B, Keep d a y S g (line y.X) B H ∧
    Paint a y (3*gauge y) (B-H)

variable {d d' : Date} {a : Hall K} {y y' : Slip} {u : Grounds K} {H : Fn K}

theorem Palette.reservoir [ArcTheory] [ElemTheory]
    {S : Hy (Set Stamp)} {g}
    (h : Palette a y u) (ms : Masks a y) (p : 0 < y.X)
    (s : Shard d a y S g) (m : Mosaic a y g) :
    Reservoir d a y (plate a y.X u g).H :=
  ⟨_, _, _, h.keep s p, ((h.base_panel ms).mono
    (by linarith only [gauge_nn y])).sub (h.graph_panel ms m)⟩

theorem Reservoir.debut (s : Season d a y) (m : Debut Rules.vortex d a y H) :
    Reservoir d a y H := by
  obtain ⟨_, _, k⟩ := Keep.debut s m
  refine ⟨_, _, _, k, ?_⟩
  rw [sub_self]
  exact ⟨.zero (mul_nonneg (by norm_num) (gauge_nn y)), fun _ _ _ _ => rfl,
    fun _ _ _ _ => rfl⟩

theorem Advance.time (p : Advance d d' a y y') (h : Time y.time.inherited H) :
    Time y'.time.inherited H := by
  obtain ⟨i, v⟩ := ev_exists.mp p.inheritance
  have ne := p.second.time_pos.ne'
  have f : IntK (y.time.inherited / y'.time.inherited) :=
    ⟨i, (p.first.nu.div p.second.nu ne).congr v⟩
  intro t ht
  apply h
  rw [Turn, ← div_mul_cancel₀ y.time.inherited ne, mul_assoc, mul_div_assoc]
  exact f.mul ht

/-- The shelf components we want to file. -/
def Caption (d : Date) (a : Hall K) (y : Slip) (p : Plate K) (far sky : Fn K) : Prop :=
  ∃ S : Hy (Set Stamp), ∃ g u,
    Shard d a y S g ∧ Shelf (width y 80) y.time.inherited a.mz u ∧
    u.far = far ∧ u.sky = sky ∧
    Set.EqOn (plate a y.X u g).S p.S slit ∧
    Set.EqOn (plate a y.X u g).H p.H slit

variable {p : Plate K} {far sky : Fn K}

/-- If not fully covered, and through the low line or anywhere we
might have to enforce axial symmetry, we use that the background is
already axial through the orbit. -/
private theorem anchor {S : Hy (Set Stamp)} {g B}
    (k : Keep d a y S g (seam y.X) B p.H)
    (t : SkyTag a y p sky) {z} (hz : z ∈ slit) (e : g.cover z ≠ 1) :
    B z = avg B z ∨ seam y.X ≤ a.R z.1 ∧ sky z = 1 := by
  by_cases l : a.R z.1 ≤ seam y.X
  · exact Or.inl (avg_of_axial (k.guard z hz l e)).symm
  by_cases m : sky z = 1
  · exact Or.inr ⟨le_of_not_ge l, m⟩
  obtain ⟨r, _, ax⟩ := t.tag z hz m
  have b : 9/100 ≤ a.R z.1 := le_trans (by norm_num) r
  have v : AxialAt B z := by
    intro θ
    rw [k.off hz (no_zone b), k.off (slit_rot hz θ) (no_zone (by rwa [R_rot]))]
    exact ax θ
  exact Or.inl (avg_of_axial v).symm

theorem Reservoir.caption [IntegrationTheory] [GenericAPI.FubiniTheory] [GenericAPI.BoundTheory]
    (h : Reservoir d a y H) (i : Advance d d' a y y') (w : 3*gauge y ≤ width y' 80)
    (same : ∀ z ∈ slit, Zone a y.X z.1 → p.H z = H z)
    (finish : Finale Rules.island d' a y y' p.H)
    (graph : Paint a y' (width y' 80) p.H) (phase : Paint a y' (width y' 80) p.S)
    (conf : Confined y.X p.S) (near : OnNear a (10^7 * hem y'.X) p.S)
    (f : FarTag a y' p far) (t : SkyTag a y' p sky) :
    Caption d' a y' p far sky := by
  obtain ⟨_, _, b, k, r⟩ := h
  let B := p.H + (b - H)
  have n : Paint a y' (width y' 80) B :=
    graph.add ⟨r.regular.mono w, i.time r.time, r.spin⟩
  obtain ⟨S, g, m⟩ := k.advance i same finish
  let fields : Grounds K := ⟨far, sky, p.S, B, avg B⟩
  refine ⟨S, g, fields, m.toShard, ⟨shade_marker f.toMarker, shade_marker t.toMarker,
    phase, n, avg_regular n.regular, avg_time n.time, fun _ _ _ hz => avg_axial n.regular hz _⟩,
    rfl, rfl, i.phase fields conf near f.tag, ?_⟩
  intro z hz
  rw [m.pasting z hz]
  change g.H z + (1 - g.cover z)*base a y'.X fields z = _
  by_cases e : g.cover z = 1
  · rw [e, sub_self, zero_mul, zero_mul]
  · rw [base_whole i.second.pos (anchor m t hz e)]

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Plate.Archive
