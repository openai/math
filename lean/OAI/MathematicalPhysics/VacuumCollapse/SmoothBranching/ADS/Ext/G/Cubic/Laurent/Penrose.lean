module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Cubic.Laurent.Blowup
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Cubic.Laurent.Tune
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Cubic.Ruling

/-!
# Penrose zoom

Geometry and asymptotic calculus specific to the anisotropic dilation
towards a ray (cf. `gfast`, ruling frequencies and plane lemma).

* The plane variable is ξ. In a ruling chart the dilated point has
  coordinates (q + a² ξ₀, ξ₁, y + a (ξ₂, ξ₃)).
* We will prove estimates on a whole aperture of nearby rays at once;
  here this allows moving transversely when looking near a plane point.
* This file gives convergence (leading Laurent coefficient on germs)
  for the physical metric and the re-centered relative phases.
* A mode in a fixed gauge (`Feather`) flies at order m if its
  amplitude, boosted into the ruling frame, has that order on
  *whole* aperture patches. `Flight.ordinary` recovers the same
  order in the unboosted frame using the gauge constraint.
* `Mode.ribbon` is the plane amplitude read from a flight. We use the
  wall grade to compute its slope; in particular, zero in any
  negative order. By plane linear uniqueness, `Feather.regular`:
  flight in order zero (no poles) as soon as a leading pole would
  solve the homogeneous projected equation.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Cubic.Laurent

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
open scoped FastAdd
open scoped RealArith

open ZoomCalc

variable [Zoom]

open scoped Matrix ZoomCalc.Fast.Table ZoomCalc.Fast
open Set
variable {d : Day} {p : Packet d} {s : Bool} {r : Ruling d} {h : K}

/-! ## Apertures

We need the pole exclusion and limit equations on patches, for the
Penrose zoom and its derivatives at the ray to work. Use a halo
on the negative side of the wall; uniqueness on the positive side
controls it too (`reach`). `bank` parametrizes one ray, which sits
in `sail` (in chart coordinates), mapped into `land`.
-/

def Halo (h : K) := 0 ≤ h ∨ High wallFee h

abbrev bank (d : Day) :=
  (Mesh.disc wallFee (Zs d)).cut {h | Halo h}

abbrev sail (d : Day) :=
  (Mesh.disc wallFee (Ruling.patch d)).cut {v | Halo (v 1)}

abbrev land (d : Day) :=
  (Mesh.disc wallFee (stage d)).cut {x | Halo (z x)}

theorem Halo.stable (a : Halo h) {k} (b : High wallFee (k - h)) : Halo k := by
  rcases a with a|a
  · refine (le_or_gt 0 k).imp id (fun n => b.of_abs_le ?_)
    rw [abs_of_neg n]
    exact (neg_le_neg (sub_le_self k a)).trans (neg_le_abs _)
  · right; simpa only [sub_add_cancel] using b.add a

theorem wall_land' {x} (hx : z x = 0) : x ∈ (land d).s :=
  ⟨.inr (yard_wall hx), .inl hx.ge⟩

theorem bank_zero (c : d.Sound) : 0 ∈ (bank d).s :=
  ⟨Zs.zero c, .inl le_rfl⟩

omit [Zoom] in
private theorem fee_le : wallFee ≤ 1/100 := by unfold wallFee; rarith

omit [Zoom] in
private theorem fee_ge : σG/2 ≤ wallFee := by unfold wallFee; rarith

section
variable [SpoolTheory]

theorem land_le [Catalyst.Theory] (p : Packet d) : (land d).pad ≤ p.ice.pad := by
  apply Mesh.pad_mono
  refine Mesh.cut_le.trans ?_
  rw [← Mesh.cord_self]
  exact Mesh.cord_mono p.rate_mem.2 le_rfl .rfl

theorem wide_land (c : d.Sound) : Wide (land d) := by
  have k := (Zs.belt c).cozy
  refine ⟨Mesh.cozy_disc ?_, fee_le⟩
  intro x hx y hy
  exact ⟨k.sub hx.1 (k.disc hx.1 hy), Halo.stable hx.2 (z_high_sub hy)⟩

theorem cozy_bank (c : d.Sound) : (bank d).Cozy := by
  refine Mesh.cozy_disc ?_
  intro h hh u hu
  exact ⟨Zs.disc_subset c hh.1 hu, Halo.stable hh.2 hu⟩

theorem bank_Icc (c : d.Sound) (hh : h ∈ Zs d) : Icc 0 h ⊆ (bank d).s :=
  fun _ hu => ⟨Zs.Icc c hh hu, .inl hu.1⟩

theorem wide_sail [Bell.WindowTheory] (c : d.Sound) : Wide (sail d) := by
  refine ⟨Mesh.cozy_disc ?_, fee_le⟩
  intro v hv w hw
  exact ⟨Ruling.disc_patch c hv.1 hw, Halo.stable hv.2 (High.apply hw 1)⟩

end

theorem map_pt (a : r.OK) : (bank d).pad.Map (sail d).pad r.pt := by
  rw [sail, Mesh.pad_cut]
  exact ((a.pt_map _).mono_left (Mesh.pad_mono Mesh.cut_le)).cut (fun _ hu => hu.2)

theorem sail_view (r : Ruling d) {v} (hv : v ∈ (sail d).s) :
    ∃ j q y h, h ∈ (bank d).s ∧ (r.line j q y).OK ∧ v = (r.line j q y).pt h := by
  obtain ⟨_, _, _, _, hh, e, rfl⟩ := r.patch_view hv.1
  exact ⟨_, _, _, _, ⟨hh, hv.2⟩, e, rfl⟩

section
variable [RulingTheory] (c : d.Sound) (r : Ruling d)
include c

theorem z_chart {v} (hv : v ∈ (sail d).s) : z (r.chart v) = v 1 := by
  obtain ⟨_, _, _, _, hh, e, rfl⟩ := sail_view r hv
  exact (e.point c hh.1).z_eq

theorem hol_chart {v} (hv : v ∈ (sail d).s) : HolAt r.chart v := by
  obtain ⟨_, _, _, _, hh, e, rfl⟩ := sail_view r hv
  exact (e.point c hh.1).holAt

theorem map_chart : (sail d).pad.Map (land d).pad r.chart := by
  rw [land, Mesh.pad_cut]
  refine ((RulingTheory.chart c r fee_ge).mono_left (Mesh.pad_mono Mesh.cut_le)).cut ?_
  intro v hv
  change Halo _
  rw [z_chart c r hv]
  exact hv.2

theorem fringe_jac : Fringe (sail d).pad 0 (Cal.Jac r.chart) :=
  (RulingTheory.jac c r fee_ge).restrict (Mesh.pad_mono Mesh.cut_le)

end

/-- Ruling adapted to a packet leg. Need not carry its particular
chord label: we work even on inactive windows. -/
structure Orbit (p : Packet d) (s : Bool) (r : Ruling d) : Prop where
  ok : r.OK
  tilt : r.tilt = p.tilt
  leg : r.leg = s

namespace Orbit
variable (o : Orbit p s r)
include o

theorem pen : p.pen = r.pen :=
  congrArg d.fleet.pen o.tilt.symm

theorem flip : Orbit p (!s) r.flip :=
  ⟨o.ok.flip, o.tilt, congrArg (!·) o.leg⟩

theorem change {j q y} (h : (r.line j q y).OK) : Orbit p s (r.line j q y) :=
  ⟨h, o.tilt, o.leg⟩

theorem pt_mem (a : h ∈ (bank d).s) : r.pt h ∈ (Laurent.sail d).s :=
  (map_pt o.ok).maps a

variable [RulingTheory]

theorem map : (bank d).pad.Map (land d).pad r.x :=
  (map_chart p.sound r).comp (map_pt o.ok)

theorem fringe : Fringe (bank d).pad 0 r.J :=
  (fringe_jac p.sound r).comp (map_pt o.ok)

theorem x_mem (a : h ∈ (bank d).s) : r.x h ∈ (Laurent.land d).s :=
  o.map.maps a

theorem line : r.Line := o.ok.line p.sound

theorem point (a : h ∈ Zs d) : r.Point h := o.line.point a

theorem q (a : h ∈ Zs d) : p.pen.q s (r.x h) = r.q := by
  rw [o.pen, ← o.leg]
  exact (o.point a).q

theorem y (a : h ∈ Zs d) : p.pen.y s (r.x h) = r.n := by
  rw [o.pen, ← o.leg]
  exact (o.point a).y

theorem base : r.Point 0 := o.point (Zs.zero p.sound)

theorem wall : z (r.x 0) = 0 := o.base.z_eq

end Orbit

/-- An interior plane point. -/
structure Inside (d : Day) (h : K) : Prop where
  sound : d.Sound
  mem : h ∈ Zs d
  pos : 0 < h

def depth (h : K) : ℝ :=
  Classical.epsilon (ExactPrice · h.sin)

def focus (h : K) : ℝ :=
  max 10 (depth h)

def post (h : K) : KV 4 := point 0 h 0

/-- Mesh for the zoom, close to a post, where sin⁻² (needed in
physical variables) can be handled by the regularity calculus. -/
def scopeMesh (h : K) :=
  Mesh.disc (focus h) (disc (focus h) (post h))

theorem cozy_scopeMesh : (scopeMesh h).Cozy :=
  Mesh.cozy_disc fun _ hv _ hw => High.sub_trans hw hv

theorem scopeMesh_post : post h ∈ (scopeMesh h).s := mem_disc_self

private theorem small {ξ} (hξ : ξ ∈ (scopeMesh h).s) : High 10 (ξ - post h) :=
  High.mono hξ (le_max_left ..)

private theorem height {ξ} (hξ : ξ ∈ (scopeMesh h).s) : High 10 (ξ 1 - h) :=
  (small hξ).apply 1

omit [Zoom] in
private theorem fee_ten : wallFee ≤ 10 := fee_le.trans (by norm_num)

private theorem fringe_scopeMesh : Fringe (scopeMesh h).pad 10 (fun ξ => ξ - post h) where
  lift := .sub .id (.const _)
  price hξ := (small hξ).price
  arc k := k.plot.1.sub (.const _)

namespace Inside
variable (b : Inside d h)
include b

theorem bank : h ∈ (Laurent.bank d).s := ⟨b.mem, .inl b.pos.le⟩

variable [SpoolTheory]

theorem sin : h.sin ≠ 0 := by
  obtain ⟨x, hx, e⟩ := b.mem
  rw [← e, ← omega_eq]
  have hz : 0 < z x := e.symm ▸ b.pos
  exact ((half_pos hz).trans_le (omega_lower hz.le)).ne'

theorem map : (scopeMesh h).pad.Map (Laurent.bank d).pad (fun ξ => ξ 1) := by
  constructor
  · exact LiftsOn.id.apply 1
  intro f k
  refine ⟨⟨k.plot.1.apply 1, fun _ ht =>
    High.mono (High.apply (k.plot.2 ht) 1) (fee_ten.trans (le_max_left ..))⟩,
    fun _ ht => (cozy_bank b.sound).sub b.bank ((height (k.maps ht)).mono fee_ten)⟩

theorem fringe : Fringe (scopeMesh h).pad 0 (fun ξ => ξ 1) where
  lift := b.map.lift
  price hξ := Zs.price b.sound (b.map.maps hξ).1
  arc k := k.plot.1.apply 1

theorem weight [ElemTheory] [ArcTheory] :
    Fringe (scopeMesh h).pad (-(2 * depth h)) (fun ξ => ((ξ 1).sin ^ 2)⁻¹) := by
  have a : ExactPrice (depth h) h.sin := Classical.epsilon_spec (exists_exact b.sin)
  have k (ξ) (hξ : ξ ∈ (scopeMesh h).s) : ExactPrice (depth h) (ξ 1).sin := by
    have d₁ : High (focus h) (ξ 1 - h) := High.apply hξ 1
    obtain ⟨_, t, q⟩ := d₁.mono (le_max_right ..)
    simpa only [add_sub_cancel] using a.add (q.sin_sub.high t)
  exact ((b.fringe.sin.pow 2).reprice (fun ξ hξ => (k ξ hξ |>.pow 2).price)).inv
    (fun ξ hξ => (k ξ hξ |>.pow 2).low)

end Inside

/-! ### Dilation -/

def drift (a : K) (ξ : KV 4) : KV 4 :=
  point (a * ξ 0) 0 (screen ξ)

def shift (r : Ruling d) (a : K) (ξ : KV 4) : KV 4 :=
  r.pt (ξ 1) + a • drift a ξ

variable {a : K} {ξ : KV 4}

theorem shift_zero (r : Ruling d) (ξ) : shift r 0 ξ = r.pt (ξ 1) := by
  rw [shift, zero_smul, add_zero]

theorem shift_height : shift r a ξ 1 = ξ 1 := by
  change ξ 1 + a * 0 = _
  rw [mul_zero, add_zero]

theorem shift_q : shift r a ξ 0 = r.q + a ^ 2 * ξ 0 := by
  change r.q + a * (a * ξ 0) = _
  rw [sq, mul_assoc]

theorem shift_post (r : Ruling d) (a h) : shift r a (post h) = r.pt h := by
  have z : drift a (post h) = 0 := by
    change point (a*0) 0 (screen (point _ _ _)) = _
    rw [screen_point, mul_zero]
    exact point_screen (0 : KV 4)
  rw [shift, z, smul_zero, add_zero]
  rfl

theorem shift_linear (r : Ruling d) (a : K) :
    shift r a = fun ξ => r.pt 0 + deltaM a *ᵥ ξ := by
  ext ξ i
  rw [Pi.add_apply, deltaM, Matrix.mulVec_diagonal]
  fin_cases i
  · change _ = _ + a^((2:ℕ):ℤ) * ξ 0
    rw [zpow_natCast]
    exact shift_q
  · change _ = 0 + a^(0:ℤ) * ξ 1
    rw [zero_add, zpow_zero, one_mul]
    exact shift_height
  · change _ = _ + a^(1:ℤ) * ξ 2
    rw [zpow_one]; rfl
  · change _ = _ + a^(1:ℤ) * ξ 3
    rw [zpow_one]; rfl

theorem hol_shift : HolAt (shift r a) ξ := by
  rw [shift_linear]
  exact (HolAt.const _).add (HolAt.id.linear (deltaM a).mulVecLin)

theorem jac_shift [ArcTheory] : Cal.Jac (shift r a) ξ = deltaM a := by
  apply Matrix.ext_of_mulVec_single
  intro i
  rw [← Ruling.dif_jac hol_shift, shift_linear]
  let v : KV 4 := Pi.single i (1:K)
  have h := (HasDifZ.const (r.pt 0)).add
    ((HasDifZ.id (x := ξ) (v := v)).linear (deltaM a).mulVecLin)
  rw [zero_add] at h
  exact h.difZ

private abbrev trackPad (h) := disk.prod (scopeMesh h).pad

private theorem u_fringe : Fringe (scopeMesh h).pad 10 (fun ξ => ξ 0) :=
  (fringe_scopeMesh.apply 0).congr (fun ξ _ => sub_zero (ξ 0))

private theorem drift_fringe :
    Fringe (trackPad h) 10 (fun z => drift (dilate z.1) z.2) := by
  refine Fringe.pi (splitVec _ ((fringe_dilate.left.mul u_fringe.right).mono (by norm_num))
    .zero (fun i => ?_))
  refine (fringe_scopeMesh.right.apply (yyIx i)).congr (fun z _ => ?_)
  beta_reduce
  rw [Pi.sub_apply, post, drift, pt_side, pt_side, Pi.zero_apply, sub_zero]
  rfl

private theorem close_drift {t : K} (ht : t ∈ delta) (hξ : ξ ∈ (scopeMesh h).s) :
    High 10 (shift r (dilate t) ξ - r.pt (ξ 1)) := by
  rw [shift, add_sub_cancel_left]
  exact (((high_dilate ht).price.smul
    (drift_fringe.price (x := (t, ξ)) ⟨ht, hξ⟩)).high (by norm_num))

private theorem close_shift {t : K} (ht : t ∈ delta) (hξ : ξ ∈ (scopeMesh h).s) :
    High 10 (shift r (dilate t) ξ - r.pt h) :=
  (close_drift ht hξ).sub_trans (r.pt_disc _ _ (height hξ))

private theorem slope_step [ArcTheory] {I I₀ : Type} [Reps I I₀]
    {P : Pad I} {M : Mesh (KV 4)} (c : M.Cozy)
    {f : KV 4 → K} {r q : ℝ} (hq : M.cost ≤ q) (hf : Fringe M.pad r f)
    {x v : I → KV 4} {t : I → K}
    (hx : P.Map M.pad x) (hv : Fringe P q v) (ht : P.Map disk t) :
    Fringe P (r + q - M.cost) (fun i => slopeZ f (x i) (v i) (t i)) := by
  refine (slope_fringe (f := fun _ => f) hf.right c hx (hv.mono hq) ht).reprice ?_
  intro i hi
  have k := hx.maps hi
  have b := hv.price hi
  have z := hf.hol_disc c k
  have bound : ∀ y ∈ disc M.cost (x i), Price r (f y) :=
    fun _ hy => hf.price (c.sub k (c.disc k hy))
  by_cases e : t i = 0
  · rw [e, slopeZ_zero]
    exact z.price_difZ_disc bound mem_disc_self b
  rw [slopeZ_of_ne _ _ _ e]
  obtain ⟨_, w⟩ := exists_exact e
  exact (w.inv.price.smul (z.price_sub_disc bound
    (mapsTo_line_disc _ (b.mono hq) (ht.maps hi)) mem_disc_self
    (by rw [add_sub_cancel_left]; exact w.price.smul b))).mono (by linarith only)

namespace Orbit
variable [SpoolTheory] [Bell.WindowTheory]
variable (o : Orbit p s r) (b : Inside d h)
include o b

private theorem map_shift :
    (trackPad h).Map (sail d).pad (fun z => shift r (dilate z.1) z.2) :=
  (((map_pt o.ok).comp b.map).comp .right).move_add (wide_sail p.sound).cozy
    (fringe_dilate.left.smul drift_fringe)
    fun _ hz => (close_drift hz.1 hz.2).mono fee_ten

theorem shift_mem {j} (hj : j ∈ p.S.set) (hξ : ξ ∈ (scopeMesh h).s) :
    shift r (p.S.a j) ξ ∈ (sail d).s := by
  rw [← p.S.dilate_t]
  exact (o.map_shift b).maps (x := (p.S.t j, ξ)) ⟨p.S.mem hj, hξ⟩

theorem moving {m} {u : K → KV 4 → Form} {H}
    (g : Shows p.S (sail d).pad m u H) :
    Shows p.S (scopeMesh h).pad m (fun j ξ => u j (shift r (p.S.a j) ξ))
      (fun ξ => H (r.pt (ξ 1))) := by
  simpa only [p.S.dilate_t, dilate_zero, shift_zero] using g.move (o.map_shift b)

end Orbit

/-! ### Relative phases -/

/-- Read frequency v and offset u from a phase. We reference all
phases to the ray's base at the wall, not the current point. -/
structure Relative (p : Packet d) (r : Ruling d)
    (φ : K → KV 4 → K) (v : KV 4) (u : K → K) : Prop where
  zero : u 0 = 0
  hol : ∀ h ∈ (bank d).s, HolAt u h
  lift : LiftsOn u (bank d).s
  window {h : K} : Inside d h →
    Shows p.S (scopeMesh h).pad 0
      (fun j ξ => KC.wave (φ j (r.chart (shift r (p.S.a j) ξ)) - φ j (r.x 0)))
      (fun ξ => KC.wave (v ⬝ᵥ ξ + u (ξ 1)))

theorem Relative.add {φ ψ v w u t}
    (a : Relative p r φ v u) (b : Relative p r ψ w t) :
    Relative p r (φ+ψ) (v+w) (u+t) where
  zero := by rw [Pi.add_apply, a.zero, b.zero, zero_add]
  hol _ h := (a.hol _ h).add (b.hol _ h)
  lift := a.lift.add b.lift
  window h := ((a.window h).mul (b.window h)).congr
    (fun _ _ _ _ => by rw [← KC.wave_add, sub_add_sub_comm]; rfl)
    (fun _ _ => by rw [← KC.wave_add, add_add_add_comm, add_dotProduct]; rfl)

def frequency (p : Packet d) (r : Ruling d) :=
  Plane.freq (r.screenTilt p.m.tilt) p.κ

def offset (p : Packet d) (s : Bool) (r : Ruling d) (i) (h) :=
  p.C i s (r.x h) - p.C i s (r.x 0)

private theorem point_dot (a b y) (ξ : KV 4) :
    point a b y ⬝ᵥ ξ = a * ξ 0 + (b * ξ 1 + y ⬝ᵥ screen ξ) := by
  rw [dotProduct, Fin.sum_univ_succ, Fin.sum_univ_succ]
  rfl

namespace Orbit
variable [SpoolTheory] [Bell.WindowTheory] [RulingTheory]
  (o : Orbit p s r)
include o

theorem U_near (a : h ∈ Zs d) {w} (hw : w ∈ disc wallFee (r.pt h)) :
    p.U s (r.chart w) = p.U s (r.x 0) + (w 0 - r.q) := by
  rw [Packet.U, Packet.U, o.pen, ← o.leg, o.base.q, (o.ok.near p.sound a hw).2.1]
  exact (Tune.windows p).u_affine (le_trans (by norm_num) p.ret_mem.1)
    (o.ok.close p.sound) _ (High.mono (High.apply hw 0) wallFee_pos.le)

variable [ElemTheory]

private theorem transverse_derivative (a : h ∈ Zs d) (i ξ) :
    lambda i * ξ 0 +
      difZ (p.B i s ∘ r.chart) (r.pt h) (drift 0 ξ) =
    frequency p r i ⬝ᵥ ξ := by
  let L : KV 4 →ₗ[K] KV 2 := ⟨⟨screen, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  have g : HasDifZ screen (r.pt h) (drift 0 ξ) (screen ξ) := by
    have e : screen ξ = screen (drift 0 ξ) := (screen_point ..).symm
    conv => arg 4; rw [e]
    exact HasDifZ.id.linear L
  have k := Axis.fill_dif r.axis o.ok.pt_room.good g
  rw [r.pt_y] at k
  have y := k.congr (g := fun w => p.pen.y s (r.chart w))
    (Filter.eventually_of_mem (disc_mem_nhdsZ wallFee) (fun w hw => by
      rw [o.pen, ← o.leg]
      exact (o.ok.near p.sound a hw).2.2.symm))
  let M : KV 3 →ₗ[K] K :=
    { toFun := fun w => slope i * (p.κ.sqrt * (p.m.tilt ⬝ᵥ w))
      map_add' := fun _ _ => by rw [dotProduct_add, mul_add, mul_add]
      map_smul' := fun _ _ => by
        rw [dotProduct_smul, mul_smul_comm, mul_smul_comm]; rfl }
  have e : difZ (p.B i s ∘ r.chart) (r.pt h) (drift 0 ξ) =
      slope i * (p.κ.sqrt * (p.m.tilt ⬝ᵥ r.axis.tangent r.y (screen ξ))) :=
    (y.linear M).difZ
  rw [e, frequency, Plane.freq, point_dot, zero_mul, zero_add,
    smul_dotProduct, Ruling.screenTilt, Axis.tilt_dot, smul_eq_mul, mul_assoc]

variable [ArcTheory] [Catalyst.Theory] [Clef]

/-- Local plane-wave behavior of one phase under the anisotropic zoom. -/
theorem relative (i) :
    Relative p r (p.legPhase i s) (frequency p r i) (offset p s r i) := by
  let B := p.B i s ∘ r.chart
  let C := p.C i s ∘ r.chart
  let base := p.C i s (r.x 0)
  have fb : Fringe (sail d).pad (-3/10) B :=
    ((p.pitch.B i s).restrict (land_le p)).comp (map_chart p.sound r)
  have fc : Fringe (sail d).pad (-6/10) C :=
    ((p.pitch.C i s).restrict (land_le p)).comp (map_chart p.sound r)
  have fu := fc.comp (map_pt o.ok)
  refine ⟨sub_self _, fun _ ht =>
    (fu.holAt (cozy_bank p.sound) ht).sub (.const _), fu.lift.sub (.const _), ?_⟩
  intro h b
  let q := C (r.pt h)
  let a := dilate
  let D (z : K × KV 4) :=
    slopeZ B (r.pt (z.2 1)) (drift (a z.1) z.2) (a z.1)
  let E (z : K × KV 4) :=
    C (shift r (a z.1) z.2)
  have w := (wide_sail p.sound).cozy
  have k : (sail d).cost = wallFee := rfl
  have df : Fringe (trackPad h) 0 D :=
    (slope_step w fee_ten fb (((map_pt o.ok).comp b.map).comp .right)
      drift_fringe ((fringe_dilate.map (fun _ ht =>
        (high_dilate ht).mono (by norm_num))).comp .left)).mono
      (by rw [k]; linarith only [fee_le])
  have ef : Fringe (trackPad h) 0 (fun z => E z - q) := by
    have base_mem := o.pt_mem b.bank
    refine ((fc.comp (o.map_shift b)).sub (.const (fc.price base_mem))).reprice ?_
    intro z hz
    have c := close_shift (r := r) hz.1 hz.2
    exact ((fc.hol_disc w base_mem).price_sub_disc (fun _ hy =>
      fc.price (w.sub base_mem hy)) (c.mono fee_ten) mem_disc_self c.price).mono
        (by rw [k]; linarith only [fee_le])
  let F t ξ := KC.wave (lambda i * ξ 0 + D (t, ξ) + (E (t, ξ) - base))
  have ff : Fringe (trackPad h) 0 (Function.uncurry F) := by
    have g : Fringe (trackPad h) 0 (fun z => lambda i * z.2 0) :=
      ((Fringe.const (Catalyst.Theory.triad.lambda_price i).price).mul
        u_fringe.right).mono (by norm_num)
    have j := ((g.add df).add ef).wave.mul (.const (Price.wave (q-base)))
    rw [add_zero] at j
    exact j.congr fun z _ => by beta_reduce; rw [← KC.wave_add, add_assoc, sub_add_sub_cancel]; rfl
  refine (Shows.of_fringe (F := F) ff).congr (fun j hj ξ hξ => ?_) (fun ξ hξ => ?_)
  swap
  · simp only [F, D, a, E, dilate_zero, slopeZ_zero, shift_zero]
    unfold B
    rw [o.transverse_derivative (b.map.maps hξ).1]
    rfl
  let w₁ := shift r (p.S.a j) ξ
  have hw : w₁ ∈ disc wallFee (r.pt h) := by
    rw [show w₁ = shift r (dilate (p.S.t j)) ξ by rw [p.S.dilate_t]]
    exact (close_shift (p.S.mem hj) hξ).mono fee_ten
  have u := o.U_near b.mem hw
  unfold w₁ at u
  rw [shift_q, add_sub_cancel_left] at u
  have n : B (r.pt (ξ 1)) = p.B i s (r.x 0) := by
    change p.B i s (r.x _) = _
    rw [Packet.B, Packet.B, o.y (b.map.maps hξ).1, o.y (Zs.zero p.sound)]
  have kn := p.S.ne hj
  simp only [F, D, a, E, p.S.dilate_t, slopeZ_of_ne _ _ _ kn, n]
  rw [← shift]
  simp only [B, C, Function.comp_apply, base, Packet.legPhase, Packet.note, Packet.A, u, smul_eq_mul]
  congr 1
  field_simp
  ring

end Orbit

theorem frequency_sum [Catalyst.Theory] (p : Packet d) (r : Ruling d) :
    ∑ i, frequency p r i = 0 := by
  ext k
  rw [Finset.sum_apply]
  revert k
  unfold frequency Plane.freq
  refine splitVec _ Catalyst.Theory.triad.lambda_sum (Finset.sum_const_zero) (fun _ => ?_)
  simp only [pt_side, Pi.smul_apply, smul_eq_mul, ← Finset.sum_mul,
    Catalyst.Theory.triad.slope_sum, zero_mul, Pi.zero_apply]

def sideOffset (p : Packet d) (s : Bool) (r : Ruling d) (i) :=
  offset p s r (i+1) + offset p s r (i+2)

theorem Orbit.relative_pair [SpoolTheory] [Bell.WindowTheory] [RulingTheory]
    [ElemTheory] [ArcTheory] [Catalyst.Theory] [Clef] (o : Orbit p s r) (i) :
    Relative p r (φ2 d s i p) (-frequency p r i) (sideOffset p s r i) := by
  have e := frequency_sum p r
  rw [Word.cyc _ i] at e
  rw [neg_eq_of_add_eq_zero_right e]
  exact (o.relative _).add (o.relative _)

/-! ### The compact expressions -/

open Magnify

def lifted (p : Packet d) (r : Ruling d) (f : K → Field4) (j : K) (v : KV 4) : Form :=
  boost (p.S.a j) (frame (Cal.Jac r.chart v) (f j (r.chart v)))

private def raw (r : Ruling d) (v : KV 4) :=
  (Cal.Jac r.chart v)ᵀ * d.g (r.chart v) * Cal.Jac r.chart v

private def center (g : Sq 4 K) : Sq 4 K :=
  Matrix.of fun i k => if wt i + wt k = 2 then g i k else 0

private def rosen (c : K) (y : Sq 2 K) : Sq 4 K :=
  !![0, c, 0, 0;
     c, 0, 0, 0;
     0, 0, y 0 0, y 0 1;
     0, 0, y 1 0, y 1 1]

private theorem center_form (a : K) (g : Sq 4 K) (s : g 0 1 = g 1 0) :
    a • center g = rosen (a * g 1 0) (a • yy g) := by
  ext i k
  fin_cases i <;> fin_cases k <;>
    first
    | exact mul_zero a
    | rfl
    | exact congrArg (a*·) s

private theorem centered (b : r.Point (ξ 1)) :
    ((ξ 1).sin ^ 2)⁻¹ • center (raw r (r.pt (ξ 1))) = r.thread.metric ξ := by
  change _ • center (r.g _) =
    rosen (-(r.D _ / _)) (Lt _ ^ 2 • r.H _)
  rw [center_form _ _ (b.symm.apply _ _), b.g, Pi.single_eq_same, b.yy,
    smul_smul, Lt, div_pow, mul_neg]
  simp only [div_eq_inv_mul]

private theorem lower_zero (b : r.Point h) (i k) (l : wt i + wt k < 2) :
    r.g h i k = 0 := by
  unfold wt at l
  have e : (i = 1 ∧ k ≠ 0) ∨ (k = 1 ∧ i ≠ 0) := by split_ifs at l <;> omega
  rcases e with ⟨rfl, e⟩|⟨rfl, e⟩
  · rw [b.g, Pi.single_eq_of_ne e]
  · rw [b.symm.apply 1, b.g, Pi.single_eq_of_ne e]

theorem frame_cast (J g) :
    frame J (castM g) = castM (Jᵀ * g * J) := by
  rw [frame, castM_mul, castM_mul, castM_transpose]

theorem castM_entry (g : Sq 4 K) (i k) : castM g i k = algebraMap K KC (g i k) := rfl

theorem castM_smul (a : K) (g : Sq 4 K) : castM (a • g) = a • castM g := by
  ext1 i k
  rw [castM_entry, Matrix.smul_apply, smul_eq_mul, map_mul,
    Matrix.smul_apply, castM_entry, Algebra.smul_def]

/-- Preliminary convergence of the baseline in the moving frame
before shifting: even the entries multiplied by negative powers are
regular due to the ruling null coordinates on the whole aperture. -/
private theorem baseline [RulingTheory] [SpoolTheory] [Catalyst.Theory]
    (p : Packet d) (r : Ruling d) :
    Shows p.S (sail d).pad 0 (lifted p r (fun _ => sheet d))
      (fun v => castM (center (raw r v))) := by
  have j := fringe_jac p.sound r
  have g := (p.fringe_g.restrict (land_le p)).comp (map_chart p.sound r)
  have f : Fringe (sail d).pad (0+0+0) (raw r) :=
    (j.transpose.matMul g).matMul j
  refine Shows.matrix (fun i k => ?_)
  have c := ((Shows.fixed (S := p.S) f).entry i k).ofK
  suffices z : Shows p.S (sail d).pad 0
      (fun t v => p.S.a t ^ (wt i + wt k - 2) • (raw r v i k : KC))
      (fun v => (center (raw r v) i k : KC)) from
    z.congr_left fun t ht v _ => by
      rw [lifted, boost_entry (p.S.ne ht)]
      rw [show sheet d _ = castM _ from (castM_wash _).symm, frame_cast]
      rfl
  rcases lt_trichotomy (wt i + wt k) 2 with w|w|w
  · simp only [center, Matrix.of_apply, ite_eq_right w.ne, KC.ofK_zero]
    refine Shows.zero.congr_left (fun _ _ v hv => ?_)
    have z : raw r v i k = 0 := by
      obtain ⟨_, _, _, _, a, b, rfl⟩ := sail_view r hv
      exact lower_zero (b.point p.sound a.1) i k w
    rw [z, KC.ofK_zero, smul_zero]
  · simpa only [center, Matrix.of_apply, ite_eq_left w, w, ite_true, sub_self, zpow_zero, one_smul] using c
  · simp only [center, Matrix.of_apply, ite_eq_right w.ne', KC.ofK_zero]
    exact ((c.scale (wt i + wt k - 2)).order.lower (by omega))

/-! ### Connecting to Einstein convergence -/

def blow (p : Packet d) (r : Ruling d) (h : K) : Blow where
  S := p.S
  f j := r.chart ∘ shift r (p.S.a j)
  x := post h
  g := sheet d

/-- Re-centering factor for a phase. -/
def cue (r : Ruling d) (φ : K → KV 4 → K) (j) :=
  KC.wave (-φ j (r.x 0))

theorem cue_add (r : Ruling d) (φ ψ) : cue r (φ+ψ) = cue r φ * cue r ψ := by
  funext j
  simp only [Pi.mul_apply, cue, Pi.add_apply, neg_add, KC.wave_add]

theorem at_post (p : Packet d) (r : Ruling d) (h j) :
    (blow p r h).f j (post h) = r.x h := by
  change r.chart (shift _ _ _) = _
  rw [shift_post]
  rfl

namespace Orbit
variable (o : Orbit p s r) (b : Inside d h) {j : K}
include o b
variable [RulingTheory]

theorem sym {u} (g : Plays u) : (blow p r h).Sym (u p) := by
  intro j hj
  change WAction.SymAt _ ((blow ..).f _ (post _))
  rw [at_post]
  exact g hj (o.point b.mem).ice

variable [SpoolTheory]

theorem interior : omega (r.x h) ≠ 0 := by
  rw [omega_eq, (o.point b.mem).z_eq]
  exact b.sin

variable [Bell.WindowTheory] [ArcTheory]

private theorem jac (hj : j ∈ p.S.set) (hξ : ξ ∈ (scopeMesh h).s) :
    Cal.Jac ((blow p r h).f j) ξ =
      Cal.Jac r.chart (shift r (p.S.a j) ξ) * deltaM (p.S.a j) :=
  (Ruling.jac_comp (hol_chart p.sound r (o.shift_mem b hj hξ)) hol_shift).trans
    (by rw [jac_shift])

theorem anchor : (blow p r h).Center (r.x h) (r.J h) :=
  ⟨fun _ _ => at_post .., fun _ hj =>
    (o.jac b hj scopeMesh_post).trans (by rw [shift_post]; rfl)⟩

private theorem compact (hj : j ∈ p.S.set) (hξ : ξ ∈ (scopeMesh h).s)
    (g : K → Field4) :
    (blow p r h).pull j (g j) ξ =
      ((ξ 1).sin ^ 2)⁻¹ • lifted p r g j (shift r (p.S.a j) ξ) := by
  have e : z ((blow p r h).f j ξ) = ξ 1 :=
    (z_chart p.sound r (o.shift_mem b hj hξ)).trans shift_height
  rw [Blow.pull_at (o.jac b hj hξ), omega_eq, e]
  rfl

variable [ElemTheory]

theorem window {φ v u} (a : Relative p r φ v u) {m : ℤ} {g : K → Field4} {G}
    (k : Shows p.S (sail d).pad m (lifted p r (amp φ g)) G) :
    Shows p.S (scopeMesh h).pad m ((blow p r h).view (cue r φ) g)
      (Plane.play v (fun t => KC.wave (u t) • G (r.pt t))) := by
  have z := (a.window b).smul ((Shows.fixed b.weight).smul (o.moving b k))
  rw [zero_add, zero_add] at z
  refine z.congr (fun j hj ξ hξ => ?_) fun ξ _ => ?_
  · rw [Blow.view, Pi.smul_apply, o.compact b hj hξ g, cue,
      lifted, amp, frame_smul, boost_smul]
    rw [smul_comm _ (KC.wave (-_)), smul_smul, ← KC.wave_add, sub_add_eq_add_sub,
      add_neg_cancel, zero_sub]
    rfl
  · rw [Plane.play, KC.wave_add, mul_smul, smul_comm (KC.wave (u _))]

variable [Catalyst.Theory]

theorem converges (e : Bedrock d) :
    (blow p r h).Converges (scopeMesh h) (Tint.wash r.thread.metric) := by
  have P := o.point b.mem
  have c := o.anchor b
  refine
    { cozy := cozy_scopeMesh
      mem := scopeMesh_post
      base := ?_
      det := c.det
      forward := ?_
      invert := ?_
      nice := fun j hj => by rw [c.at_x j hj]; exact p.nice_omega P.ice
      inside := fun j hj => by rw [c.at_x j hj]; exact o.interior b
      metric := fun j hj => by rw [c.at_x j hj]; exact e.metric p P.ice }
  · intro j hj
    have k : HolAt ((blow p r h).f j) (post h) :=
      (hol_chart p.sound r (o.shift_mem b hj scopeMesh_post)).comp hol_shift
    exact fun i => k.apply i
  · intro j hj
    rw [c.jac j hj, Matrix.det_mul, det_delta]
    exact mul_ne_zero P.det.ne_zero (pow_ne_zero _ (p.S.ne hj))
  · refine ((Shows.fixed b.weight).smul (o.moving b (baseline p r))).congr
      (fun j hj _ hξ => (o.compact b hj hξ _).symm) (fun _ hξ => ?_)
    rw [← castM_smul, centered (o.point (b.map.maps hξ).1), castM_wash]
    rfl

end Orbit

/-! ### Transversality of the gauge and equation projection

For the vector field `fork` used in slicing we have strong transversality,
even before taking the slope of the ray.
-/

def flatFork (d : Day) (x : KV 4) := sheet d x *ᵥ fork d x

theorem slice_direction (a : r.Point h) :
    ∃ t : Note, castM (r.J h) *ᵥ t = fork d (r.x h) ∧ t 0 ≠ 0 := by
  let v := (r.J h)⁻¹ *ᵥ d.booth.T (r.x h)
  have mv : r.J h *ᵥ v = d.booth.T (r.x h) := by
    unfold v
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr a.det.ne_zero),
      Matrix.one_mulVec]
  have e : v 0 = r.dq h ⬝ᵥ d.booth.T (r.x h) := by
    rw [← mv, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, a.dq,
      single_dotProduct, one_mul]
  have b : v 0 ≠ 0 := by rw [e]; exact a.ray.T.ne_zero
  exact ⟨castV v, by rw [castM_mulVec, mv, castV_wash]; rfl,
    (map_ne_zero (algebraMap K KC)).mpr b⟩

theorem slice_normal (a : r.Point h) :
    ((castM (r.J h))ᵀ *ᵥ flatFork d (r.x h)) 1 ≠ 0 := by
  obtain ⟨t, m, z⟩ := slice_direction a
  rw [flatFork, ← frame_mulVec _ m,
    show sheet d _ = castM _ from (castM_wash _).symm, frame_cast]
  change (castV (r.g h 1)) ⬝ᵥ t ≠ 0
  rw [a.g]
  rw [show castV _ = (Pi.single 0 (algebraMap K KC (-r.D h)) : Note) from
        funext fun i => by by_cases e : i=0 <;> simp [castV, e],
    single_dotProduct]
  exact mul_ne_zero ((map_ne_zero _).mpr (neg_ne_zero.mpr a.D)) z

/-! ## Boosting on whole apertures

The following is for one metric mode, single or pair. Its metadata
includes the frequencies and slow phase offsets used to read a plane
wave from each orbit.
-/

structure Mode (d : Day) where
  n : ℤ
  u : Part d
  φ : Signal d K
  v : Packet d → Ruling d → KV 4
  w : Packet d → Ruling d → K → K

namespace Mode
variable (f : Mode d) (p : Packet d) (r : Ruling d)

def amplitude := amp (f.φ p) (f.u p)

def lead (m) (x) := peek p.S m (fun j => f.amplitude p j x)

def air (m) (v) := peek p.S m (fun j => lifted p r (f.amplitude p) j v)

def ribbon (m) (h) := KC.wave (f.w p r h) • f.air p r m (r.pt h)

def plane (m) := Plane.play (f.v p r) (f.ribbon p r m)

end Mode

variable {f : Mode d} {m : ℤ}

structure Feather (p : Packet d) (s : Bool) (f : Mode d) : Prop where
  pos : 0 < f.n
  tuned : Tuned s f.φ f.n f.u
  tone : Tone f.φ
  straight : Straight f.φ f.n f.u
  relative ⦃r : Ruling d⦄ : Orbit p s r →
    Relative p r (f.φ p) (f.v p r) (f.w p r)
  freq (r : Ruling d) : ∃ i, f.v p r = frequency p r i ∨ f.v p r = -frequency p r i

structure Flight (p : Packet d) (s : Bool) (f : Mode d) (m : ℤ) : Prop
    extends Feather p s f where
  nonpos : m ≤ 0
  aloft ⦃r : Ruling d⦄ : Orbit p s r → Order p.S (sail d).pad m (lifted p r (f.amplitude p))

omit [Zoom] in
private theorem wt_nonneg (i) : 0 ≤ wt i := by
  unfold wt
  split_ifs <;> decide

theorem Order.lifted [RulingTheory] {g : K → Field4}
    (e : Order p.S (land d).pad m g) (r : Ruling d) :
    Order p.S (sail d).pad (m-2) (lifted p r g) := by
  have j : Order p.S (sail d).pad 0 (fun _ v => castM (Cal.Jac r.chart v)) :=
    Order.fixed (Fringe.matrix fun i k => ((fringe_jac p.sound r).entry i k).ofK)
  have a := (j.transpose.matMul (e.comp (map_chart p.sound r))).matMul j
  refine Order.matrix (fun i k =>
    (((a.entry i k).scale (wt i + wt k - 2)).mono (by
      have := wt_nonneg i; have := wt_nonneg k; omega)).congr ?_)
  intro t ht v _
  rw [Laurent.lifted, boost_entry (p.S.ne ht)]
  rfl

namespace Feather
variable (e : Feather p s f)
include e

theorem symm {j x} (hj : j ∈ p.S.set) (hx : x ∈ stage d) :
    (f.amplitude p j x).IsSymm :=
  let q : (f.u p j x).IsSymm :=
    (mem_of_mem_nhdsZ (e.tuned.plays hj hx).symm (S := {y | (f.u p j y).IsSymm}))
  q.smul _

variable [Catalyst.Theory] [SpoolTheory]

theorem land_base :
    Order p.S (land d).pad (-100*f.n) (f.amplitude p) :=
  (e.tuned.rings.sings p).order.restrict (land_le p)

theorem base [RulingTheory] : Flight p s f (-100*f.n-2) where
  toFeather := e
  nonpos := by have := e.pos; omega
  aloft _ _ := e.land_base.lifted _

end Feather

section
variable {A A₀ : Type} [Reps A A₀] [Prices A] [Arcs A] [AddCommGroup A] [Module K A]
  [Cart A] [AddCommGroup A₀] [Module ℝ A₀] [RepsCart A A₀]
variable {φ : Signal d K} {g : Signal d A} {x : KV 4}
variable [Module KC A] [IsScalarTower K KC A] [SMulCommClass K KC A] [PriceSMul KC A]
variable [ArcTheory] [ElemTheory] [Catalyst.Theory] [SpoolTheory]

theorem Tie.zoom (a : Tie φ m g) (t : Tone φ)
    (p : Packet d) (hx : z x = 0) :
    Order p.S lensMesh.pad m (fun j ξ => amp (φ p) (g p) j (zoom p.S x j ξ)) :=
  let ⟨_, b⟩ := a p x hx
  let ⟨_, c⟩ := t.tempo p
  (grade_iff p.wideIce (.inr (yard_wall hx)) (c p (twin_self p))).mp
    (b p (twin_self p)).order

end

namespace Flight
variable [Catalyst.Theory] [ArcTheory]
variable (F : Flight p s f m)
include F

theorem sky (o : Orbit p s r) :
    Shows p.S (sail d).pad m (lifted p r (f.amplitude p)) (f.air p r m) :=
  (F.aloft o).shows

theorem at_ray (o : Orbit p s r) (hh : h ∈ (bank d).s) :
    PointShows p.S m (fun j =>
      boost (p.S.a j) (frame (r.J h) (f.amplitude p j (r.x h))))
      (f.air p r m (r.pt h)) :=
  (F.sky o).point (o.pt_mem hh)

variable [RulingTheory]

/-- Restore any components suppressed by the boost. -/
theorem slice (o : Orbit p s r) (hh : h ∈ (bank d).s) :
    PointOrder p.S m (fun j => f.amplitude p j (r.x h)) ∧
      ∀ i, f.air p r m (r.pt h) 0 i = 0 := by
  have P := o.point hh.1
  obtain ⟨t, v, w⟩ := slice_direction P
  have k := (F.at_ray o hh).slice w ?_ (fun _ hj =>
    frame_sym _ (F.toFeather.symm hj P.ice))
  · exact ⟨of_order_frame P.det.ne_zero k.1, k.2⟩
  have tap := (F.straight.sings p).order.point P.ice
  have z := (Order.const (castM (r.J h))ᵀ).mulVec tap
  refine PointOrder.congr (z.mono (by have := F.nonpos; have := F.pos; omega)) ?_
  intro j _
  rw [frame_mulVec _ v, Mode.amplitude, amp, Matrix.smul_mulVec]
  rfl

variable [SpoolTheory] [Bell.WindowTheory]

/-- The bound also in *unboosted* components. -/
theorem ordinary : Shows p.S (land d).pad m (f.amplitude p) (f.lead p m) := by
  refine (F.toFeather.land_base.of_point ?_).shows
  intro x hx
  by_cases w : lit d s p x
  · obtain ⟨r, g, t, l, -, eq⟩ :=
      RulingTheory.cover p.sound hx.1 (Tune.chord_int p) (Tune.opal_lit p s w)
    have hz : z x ∈ (bank d).s := ⟨⟨_, hx.1, rfl⟩, hx.2⟩
    exact eq ▸ (F.slice ⟨g, t, l⟩ hz).1
  · refine Order.zero.congr fun j hj _ _ => ?_
    beta_reduce
    rw [Mode.amplitude, amp, F.tuned.kept hj hx.1 w, smul_zero]

theorem yy_ribbon (o : Orbit p s r) (hh : h ∈ (bank d).s) :
    yy (f.ribbon p r m h) =
      KC.wave (f.w p r h) • yy (frame (r.J h) (f.lead p m (r.x h))) := by
  have e := F.ordinary.point (o.x_mem hh)
  rw [Mode.ribbon]
  change KC.wave _ • yy (f.air p r m (r.pt h)) = _
  congr 1
  ext1 i k
  refine PointShows.eq ((F.at_ray o hh).entry _ _)
    ((e.linear ((frameL _).restrictScalars K)).entry (yyIx i) (yyIx k)) ?_
  intro j hj
  have t (i : Fin 2) : wt (yyIx i) = 1 := by fin_cases i <;> rfl
  beta_reduce
  rw [boost_entry (p.S.ne hj), t, t, show (1+1-2:ℤ)=0 from rfl, zpow_zero, one_smul]
  rfl

variable [ElemTheory]

omit [RulingTheory] [Bell.WindowTheory] in
theorem high_wall {x} (hx : z x = 0) :
    Order p.S lensMesh.pad (2*f.n)
      (fun j ξ => f.amplitude p j (zoom p.S x j ξ)) :=
  F.tuned.rings.tie.zoom F.tone p hx

theorem wall_zero {x} (hx : z x = 0) : f.lead p m x = 0 := by
  have k := (F.high_wall hx).point lens_zero
  simp only [zoom_zero] at k
  exact (F.ordinary.point (wall_land' hx)).high k
    (by have := F.nonpos; have := F.pos; omega)

theorem wall_diff_zero {x} (hx : z x = 0) (v) (h : m+2 < 2*f.n) :
    difZ (f.lead p m) x v = 0 := by
  have t := ((F.ordinary.diff (wide_land p.sound).cozy v).point
    (wall_land' hx)).scale 2
  have k := ((F.high_wall hx).shows.zoom_diff v).order.point lens_zero
  simp only [zoom_zero] at k
  simp only [zpow_ofNat] at t
  exact t.high k (by omega)

variable (o : Orbit p s r)
include o

omit [RulingTheory] [Bell.WindowTheory] in
theorem ribbon_hol (hh : h ∈ (bank d).s) :
    HolAt (f.ribbon p r m) h := by
  have w : HolAt KC.wave (f.w p r h) := ⟨_, hol_wave _⟩
  exact (w.comp ((F.relative o).hol _ hh)).smul'
    (((F.sky o).comp (map_pt o.ok)).holAt (cozy_bank p.sound) hh)

theorem fair {Z} (hz : Z ∈ Zs d) : Plane.FairAmp Z (f.ribbon p r m) where
  gloss := by
    obtain ⟨_, k⟩ := ((F.sky o).comp (map_pt o.ok)).fringe
    have l := bank_Icc p.sound hz
    exact ⟨((F.relative o).lift.wave.smul k.lift).mono l,
      fun _ ht => F.ribbon_hol o (l ht)⟩
  symm _ ht := by
    have hh := bank_Icc p.sound hz ht
    exact ((F.at_ray o hh).sym fun _ hj =>
      boost_sym _ (frame_sym _ (F.toFeather.symm hj (o.x_mem hh).1))).smul _
  slice _ ht i := by rw [Mode.ribbon, Matrix.smul_apply,
    (F.slice o (bank_Icc p.sound hz ht)).2 i, smul_zero]
  val := by
    rw [F.yy_ribbon o (bank_zero p.sound), F.wall_zero o.wall, frame, mul_zero, zero_mul]
    exact smul_zero _

open AxK Filter

/-- Derivative along the ray equals derivative in the normal:
the ordinary leading coefficient vanishes on the wall. -/
private theorem derivative :
    HasDifZ (fun t => f.lead p m (r.x t)) 0 1
      (difZ (f.lead p m) (r.x 0) (-dr (r.x 0))) := by
  have u := Zs.zero p.sound
  have X := o.base.holAt_x
  have Y := (p.beltIce.fringe_dr.holAt p.beltIce.cozy o.base.ice).comp X
  let g t := r.x t + t • dr (r.x t)
  let v := difZ r.x 0 1
  have D : HasDifZ g 0 1 (v + dr (r.x 0)) := by
    simpa only [one_smul, zero_smul, add_zero] using
      (X.hasDifZ 1).add (HasDifZ.id.smul (Y.hasDifZ 1))
  have G : g 0 = r.x 0 := by unfold g; rw [zero_smul, add_zero]
  have L := F.ordinary.holAt (wide_land p.sound).cozy (wall_land' o.wall)
  have Z := D.comp (f := g) (G.symm ▸ L)
  rw [G] at Z
  have T := (Z.congr (g := fun _ => 0)
    (eventually_of_mem (disc_mem_nhdsZ wallFee) fun t ht => F.wall_zero (by
      have P := o.point (Zs.disc_subset p.sound u ht)
      have e : g t = setZ 0 (r.x t) := by rw [setZ, P.z_eq, sub_zero]
      rw [e, p.beltIce.z_set P.ice u]))).difZ
  rw [difZ_const] at T
  rw [show -dr (r.x 0) = v - (v + dr (r.x 0)) from (sub_add_cancel_left ..).symm,
    L.difZ_dir_sub, ← T, sub_zero]
  exact (X.hasDifZ 1).comp L

theorem slope :
    Plane.slopeAt (f.ribbon p r m) =
      yy (frame (r.J 0) (difZ (f.lead p m) (r.x 0) (-dr (r.x 0)))) := by
  let L : Form →ₗ[K] Sq 2 KC := ⟨⟨yy, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  have b := bank_zero p.sound
  have u := cozy_bank p.sound
  have j : Fringe (bank d).pad 0 (fun t => castM (r.J t)) :=
    .matrix (fun i k => (o.fringe.entry i k).ofK)
  have D := ((j.transpose.holAt u b).hasDifZ 1).mul (F.derivative o) |>.mul
    ((j.holAt u b).hasDifZ 1)
  rw [F.wall_zero o.wall, mul_zero, mul_zero, zero_mul, add_zero, zero_add] at D
  have k := (((F.relative o).hol 0 b).hasDifZ 1).wave.smul' (D.linear L)
  rw [F.wall_zero o.wall, mul_zero, zero_mul, map_zero, smul_zero, zero_add,
    (F.relative o).zero, KC.wave_zero, one_smul] at k
  have e := ((F.ribbon_hol o b).hasDifZ 1).linear L
  exact e.difZ.symm.trans ((k.congr (eventually_of_mem (u.nhds b)
    fun _ ht => (F.yy_ribbon o (u.sub b ht)).symm)).difZ)

theorem slope_zero (l : m+2 < 2*f.n) :
    Plane.slopeAt (f.ribbon p r m) = 0 := by
  rw [F.slope o, F.wall_diff_zero o.wall _ l, frame, mul_zero, zero_mul]
  rfl

theorem window (b : Inside d h) :
    Shows p.S (scopeMesh h).pad m
      ((blow p r h).view (cue r (f.φ p)) (f.u p)) (f.plane p r m) :=
  o.window b (F.relative o) (F.sky o)

end Flight

private theorem bank_mon [SpoolTheory] (c : d.Sound) : mon 1 ∈ (bank d).s :=
  (cozy_bank c).sub (bank_zero c) (mem_disc.mpr (by
    rw [sub_zero]
    exact (Price.mon _).high (fee_le.trans_lt (by norm_num))))

theorem exists_inside [SpoolTheory] (c : d.Sound) : ∃ h, Inside d h :=
  ⟨_, c, (bank_mon c).1, mon_pos _⟩

private theorem reach [SpoolTheory] [ArcTheory] (c : d.Sound)
    {q} {f : K → Form} (k : Fringe (bank d).pad q f)
    (zero : ∀ h, Inside d h → f h = 0)
    (hh : h ∈ (bank d).s) : f h = 0 := by
  by_cases pos : 0 < h
  · exact zero _ ⟨c, hh.1, pos⟩
  have w : High wallFee h := hh.2.elim
    (fun z => le_antisymm z (not_lt.mp pos) ▸ High.zero) id
  have m := bank_mon c
  refine (k.hol (cozy_bank c) m).eqOn_disc_of_eventuallyEq (.const 0) ?_
    (w.sub ((Price.mon 1).high (fee_le.trans_lt (by norm_num))))
  refine Filter.eventually_of_mem (disc_mem_nhdsZ 1) fun t ht =>
    zero t ⟨c, ((cozy_bank c).sub m
      (disc_anti (fee_le.trans (by norm_num)) ht)).1, ?_⟩
  have v := (mem_disc.mp ht).abs_lt (ExactPrice.mon 1).low
  rw [abs_of_pos (mon_pos _)] at v
  exact (neg_add_cancel _).symm.trans_lt (lt_sub_iff_add_lt.mp (abs_lt.mp v).1)

theorem trial_all [SpoolTheory] (c : d.Sound)
    {g : K → Form} (a : ∀ h, Inside d h → Transverse (g h)) (hh : h ∈ Zs d) :
    Plane.Trial h g :=
  fun _ ht => a _ ⟨c, Zs.Icc c hh ⟨ht.1.le, ht.2⟩, ht.1⟩

def Free (p : Packet d) (s : Bool) (f : Mode d) (m : ℤ) :=
  ∀ ⦃r⦄, Orbit p s r → ∀ ⦃h⦄, Inside d h →
    Transverse (Plane.e₁ r.thread (f.plane p r m) h)

section

variable [SpoolTheory]

theorem Free.trial (e : Free p s f m) (o : Orbit p s r) (hh : h ∈ Zs d) :
    Plane.Trial h (Plane.e₁ r.thread (f.plane p r m)) :=
  trial_all p.sound (fun _ a => e o a) hh

variable [Catalyst.Theory] [ArcTheory] [RulingTheory]
variable [Bell.WindowTheory] [ElemTheory] [Plane.ZeroTheory]

omit [SpoolTheory] [Catalyst.Theory] [ArcTheory] [RulingTheory]
  [Bell.WindowTheory] [ElemTheory] [Plane.ZeroTheory] in
theorem Mode.air_chart (f : Mode d) (p : Packet d) (m : ℤ)
    {r r' : Ruling d} (h : r.chart = r'.chart) :
    f.air p r m = f.air p r' m := by
  unfold air lifted
  rw [h]

namespace Flight
variable (F : Flight p s f m)
include F

theorem trace (e : Free p s f m) (o : Orbit p s r) :
    (Tint.wash ((r.H 0)⁻¹) * Plane.slopeAt (f.ribbon p r m)).trace = 0 := by
  obtain ⟨Z, b⟩ := exists_inside p.sound
  obtain ⟨i, v⟩ := F.freq r
  exact Plane.ZeroTheory.trace_at (t := r.thread) i (o.line.span b.mem b.pos)
    (o.line.lens b.mem b.pos p.m.tilt) p.slot.nonneg v (F.fair o b.mem) (e.trial o b.mem)

theorem ray_zero (l : m < 0) (e : Free p s f m) (o : Orbit p s r)
    (hh : h ∈ (bank d).s) :
    f.air p r m (r.pt h) = 0 := by
  obtain ⟨_, k⟩ := ((F.sky o).comp (map_pt o.ok)).fringe
  obtain ⟨i, v⟩ := F.freq r
  refine reach p.sound k (fun t b => (smul_eq_zero.mp ?_).resolve_left
    (KC.wave_ne_zero (f.w p r t))) hh
  exact Plane.ZeroTheory.slopeKill i (o.line.span b.mem b.pos)
    (o.line.lens b.mem b.pos p.m.tilt) p.slot.nonneg v (F.fair o b.mem)
    (F.slope_zero o (by have := F.pos; omega)) (e.trial o b.mem) t ⟨b.pos.le, le_rfl⟩

theorem raise (l : m < 0) (e : Free p s f m) : Flight p s f (m+1) where
  toFeather := F.toFeather
  nonpos := by omega
  aloft r o := (F.sky o).raise (fun _ hv => by
    obtain ⟨j, q, y, _, hh, b, rfl⟩ := sail_view r hv
    rw [f.air_chart _ _ (r := r) (r' := r.line j q y) rfl]
    exact F.ray_zero l e (o.change b) hh)

end Flight

/-- Absence of poles as soon as a leading pole would obey a homogeneous
projected equation. We will apply this first to the singles, then pairs. -/
theorem Feather.regular (t : Feather p s f)
    (e : ∀ m < 0, Flight p s f m → Free p s f m) :
    Flight p s f 0 := by
  suffices k : ∀ n, -100*f.n-2 ≤ n → n ≤ 0 → Flight p s f n from
    k _ t.base.nonpos le_rfl
  intro n hn
  induction n, hn using Int.leInduction with
  | base => exact fun _ => t.base
  | succ i _ ih =>
    intro h
    have l : i < 0 := by omega
    exact (ih l.le).raise l (e i l (ih l.le))

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Cubic.Laurent
