module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Echo.SolverHatch
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Echo.SolverForge
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ward.WaveWBaseWardKDriveAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.TT.KAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ward.WaveWBaseWardKCurlbackAPI

/-!
# The obstruction via free increments

ADS qecho. A relation `Response` captures the obstruction at a single
phase. It uses the ATF cubic corner increment of *any* linearized
solution on the regular disk. The free theorem allows us to show
the response is unique, linear on its domain and equivariant for
our deck and inversion symmetries.

We use a minimal solution predicate `Cast` (including radial gauge
in some collar); `Mold` asks specifically for our working collar.

The main result here is `RingerTheory`: for compatible forcing
and prescribed drive we construct a solution, periodic when the
obstruction vanishes; also obtain the increment (a free solution)
and thus the obstruction itself by reading its ATF corner. See
`Answers` and `Rings.answers`. This works already with family estimates.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Echo

set_option autoImplicit false

@[expose] public section
noncomputable section

section

open Filter Set ZoomCalc WCart FG Cal Ext Ward
open scoped Matrix

open Collar Hatch

variable [Request] [Design] [Block]

abbrev Bell := KCyl → Collar.M3 K

def RimRadial (h : Disk K K) : Prop :=
  ∃ ε : K, 0 < ε ∧ ∀ x ∈ kTube, kZ x ≤ ε → RadialVar h x

structure Cast (f : Disk K K) (p : Bell) (h : Disk K K) : Prop where
  smooth : SmoothZ h kTube
  symm : ∀ x ∈ kTube, (h x).IsSymm
  rim : RimRadial h
  wall (w : KCyl) : FG.wall h w.1 w.2.1 = p w
  interior : ∀ x, 0 < kZ x → lin h x = kZ x ^ 4 • f x

def Shorn (s : Strip) (h : Disk K K) : Prop :=
  ∀ x ∈ kTube, s.Collar x → RadialVar h x

structure Mold (s : Strip) (f : Disk K K) (p : Bell) (h : Disk K K) : Prop
    extends Cast f p h where
  trim : Shorn s h

def jump (h : Disk K K) : Bell :=
  fun x => cornerK h (x.1 + 2*K.pi, x.2) - cornerK h x

def Response (f : Disk K K) (p q : Bell) : Prop :=
  ∃ h, Cast f p h ∧ jump h = q

variable {s : Strip} {k : ℝ} {x : KV 4} {f g h j : Disk K K} {p q : Bell}

theorem wall_mem (w : KCyl) : put w.1 w.2.1 ∈ kTube :=
  (kTube_iff _).mpr (z_put w.2.2).ge

theorem rim_of_trim (i : s.OK k) (b : Shorn s h) : RimRadial h := by
  obtain ⟨r, hr⟩ := exists_gt (k + 1.2)
  exact ⟨_, mon_pos r, fun x hx hxr => b x hx (i.collar_of_high
    ⟨_, hr, (Price.mon r).of_le ((kTube_iff x).mp hx) hxr⟩)⟩

theorem Seeded.mold (e : Seeded s f h) (n : SmoothZ h kTube) (i : s.OK k) :
    Mold s f 0 h :=
  ⟨⟨n, e.symm, rim_of_trim i e.radial, fun w => e.boundary w.1 w.2.2,
    fun x hx => e.forced x (inside hx)⟩, e.radial⟩

theorem disk_nice (e : SmoothZ h kTube) (hx : x ∈ kTube) : niceM h x :=
  niceM_zoom.mpr (smooth_hol e hx)

theorem Cast.nice (a : Cast f p h) (hx : x ∈ kTube) : niceM h x :=
  disk_nice a.smooth hx

theorem radial_add (a : RadialVar h x) (b : RadialVar j x) : RadialVar (h+j) x := by
  rw [RadialVar, Pi.add_apply, Matrix.add_mulVec, a, b, add_zero]

theorem radial_smul (a : RadialVar h x) (c : K) : RadialVar (c • h) x := by
  rw [RadialVar, Pi.smul_apply, Matrix.smul_mulVec, a, smul_zero]

theorem Cast.congr (a : Cast f p h) (e : EqOn f g kTube) :
    Cast g p h :=
  {a with interior := fun x hx => by rw [a.interior x hx, e (inside hx)]}

theorem Mold.congr (a : Mold s f p h) (e : EqOn f g kTube) :
    Mold s g p h := ⟨a.toCast.congr e, a.trim⟩

theorem Response.congr (a : Response f p q) (e : EqOn f g kTube) :
    Response g p q :=
  let ⟨_, b, c⟩ := a
  ⟨_, b.congr e, c⟩

variable [ZoomTheory]

theorem lin_slot (x) : WAction.Slot x (fun h => lin h x) :=
  WAction.dT_slot .den ..

namespace Cast

theorem add (a : Cast f p h) (b : Cast g q j) :
    Cast (f + g) (p + q) (h + j) where
  smooth := a.smooth.add b.smooth
  symm x hx := (a.symm x hx).add (b.symm x hx)
  rim :=
    let ⟨_, u, r⟩ := a.rim
    let ⟨_, v, l⟩ := b.rim
    ⟨_, lt_min u v, fun x hx w =>
      radial_add (r x hx (le_min_iff.mp w).1) (l x hx (le_min_iff.mp w).2)⟩
  wall x := by rw [wall_add, a.wall, b.wall]; rfl
  interior x hx := by
    rw [(lin_slot x).add (a.nice (inside hx)) (b.nice (inside hx)),
      a.interior x hx, b.interior x hx, Pi.add_apply, smul_add]

theorem smul (a : Cast f p h) (c : K) : Cast (c • f) (c • p) (c • h) where
  smooth := (SmoothZ.const c).smul a.smooth
  symm x hx := (a.symm x hx).smul c
  rim :=
    let ⟨_, u, r⟩ := a.rim
    ⟨_, u, fun x hx w => radial_smul (r x hx w) c⟩
  wall x := by rw [wall_smul, a.wall]; rfl
  interior x hx := by
    rw [(lin_slot x).smul c (a.nice (inside hx)), a.interior x hx, smul_comm]; rfl

theorem zero : Cast 0 0 0 where
  smooth := SmoothZ.const 0
  symm _ _ := Matrix.isSymm_zero
  rim := ⟨_, one_pos, fun _ _ _ => Matrix.zero_mulVec _⟩
  wall x := by simp [FG.wall, gamma, FG.pack]
  interior x _ := by rw [(lin_slot x).zero, Pi.zero_apply, smul_zero]

end Cast

theorem Mold.add (a : Mold s f p h) (b : Mold s g q j) :
    Mold s (f + g) (p + q) (h + j) :=
  ⟨a.toCast.add b.toCast, fun x hx r => radial_add (a.trim x hx r) (b.trim x hx r)⟩

theorem Mold.smul (a : Mold s f p h) (c : K) :
    Mold s (c • f) (c • p) (c • h) :=
  ⟨a.toCast.smul c, fun x hx r => radial_smul (a.trim x hx r) c⟩

theorem corner_add (a : SmoothZ h kTube) (b : SmoothZ j kTube) :
    cornerK (h+j) = cornerK h + cornerK j := by
  funext x
  rw [cornerK, coef_add (disk_nice a (wall_mem x)) (disk_nice b (wall_mem x)), atf_add]; rfl

theorem corner_smul (a : SmoothZ h kTube) (c : K) : cornerK (c • h) = c • cornerK h := by
  funext x
  rw [cornerK, coef_smul (disk_nice a (wall_mem x)), atf_smul]; rfl

theorem corner_zero : cornerK 0 = 0 := by
  simpa only [zero_smul] using corner_smul (h := 0) (SmoothZ.const _) 0

namespace Response

theorem add {r r'} (a : Response f p r) (b : Response g q r') :
    Response (f+g) (p+q) (r+r') := by
  obtain ⟨_, a, rfl⟩ := a
  obtain ⟨_, b, rfl⟩ := b
  refine ⟨_, a.add b, ?_⟩
  funext x
  simp only [jump, corner_add a.smooth b.smooth, Pi.add_apply]; abel

theorem smul (a : Response f p q) (c : K) : Response (c • f) (c • p) (c • q) := by
  obtain ⟨_, a, rfl⟩ := a
  refine ⟨_, a.smul c, ?_⟩
  funext x
  simp only [jump, corner_smul a.smooth, Pi.smul_apply, smul_sub]

theorem neg (a : Response f p q) : Response (-f) (-p) (-q) := by
  simpa only [neg_one_smul] using a.smul (-1)

theorem sub {r r'} (a : Response f p r) (b : Response g q r') :
    Response (f-g) (p-q) (r-r') := by
  simpa only [sub_eq_add_neg] using a.add b.neg

theorem zero : Response 0 0 0 := ⟨0, Cast.zero, funext fun x => by simp [jump, corner_zero]⟩

end Response

/-! ## Wall regularization -/

section
variable [Collar.Theory]

theorem Cast.normal (a : Cast f p h) (t) {w} (hw : w ⬝ᵥ w = 1) :
    RadialVar3 h t w := by
  obtain ⟨u, hu, r⟩ := a.rim
  apply radialVar3_side hw (a.nice (wall_mem (t, ⟨w, hw⟩)))
  have i := ((nice_const u).sub (nice_z (put t w))).eventually_pos
    (by simpa only [z_put hw, sub_zero] using hu)
  exact (Fan.in_tube.and (i.filter_mono side_le)).mono fun y e => r y e.1 (sub_pos.mp e.2).le

variable [FG.Theory]

theorem Cast.lin_nice (a : Cast f p h) (hx : x ∈ kTube) :
    niceM (lin h) x := by
  exact WAction.nice_dT (g := base K) .den (nice_z x) (FG.Theory.volume_base x).nice
    nice_base det_base_ne (a.nice hx)

theorem Cast.lin_eq (a : Cast f p h) (b : SmoothZ f kTube) (hx : x ∈ kTube) :
    lin h x = kZ x ^ 4 • f x :=
  side_eqM (a.lin_nice hx) ((disk_nice b hx).smul ((nice_z x).pow 4)) ((kTube_iff x).mp hx)
    (side_pos.mono a.interior)

variable [KmanTheory]

theorem Cast.factor (a : Cast f p h) (b : SmoothZ f kTube) (hx : x ∈ kTube) :
    lin h =ᶠ[hood x] fun y => kZ y ^ 4 • f y :=
  tube_eq hx (niceM_zoom.mp (a.lin_nice hx))
    (niceM_zoom.mp ((disk_nice b hx).smul ((nice_z x).pow 4)))
    (Eventually.of_forall fun _ => a.lin_eq b)

theorem Cast.dres (a : Cast f p h) (b : SmoothZ f kTube) (hx : x ∈ kTube) :
    FG.dres (EE.Spot.vol kBg) kBg h x = f x := by
  rw [show EE.Spot.vol kBg = baseVol K from baseVol_eq_vol.symm]
  exact stripM_factor (disk_nice b hx) (a.factor b hx)

theorem Cast.clean [Hyp.ZoomAPI] (a : Cast f p h) (b : SmoothZ f kTube)
    (t) {w} (hw : w ⬝ᵥ w = 1) : CleanVar kBg h t w := by
  have hx := wall_mem (t, ⟨w, hw⟩)
  exact ((FG.Theory.order_var_iff hw side_base (Here.of_forall (fun _ _ => radial3_base))
    (Here.of_forall (fun _ _ => clean_base))
    ⟨a.nice hx, Fan.in_tube.mono a.symm⟩ (Here.of_forall (fun t _ => a.normal t))
    .den (FG.Theory.volume_base _).nice (fun _ => baseVol_ne _)).mp
      (.of_factor (disk_nice b hx) (a.factor b hx))).self hw

end

/-! ## Free increments -/

section

variable [Collar.Theory] [FG.Theory] [Hyp.ZoomAPI]

namespace Cast

theorem driven (a : Cast 0 p h) : KDriven h p :=
  ⟨a.smooth, a.symm, a.rim, fun _ hx =>
    (lin_zero_iff (a.symm _ hx)).mp ((a.lin_eq (SmoothZ.const _) hx).trans (smul_zero _)),
    a.wall⟩

variable [CurlbackTheory]

theorem free (a : Cast 0 0 h) :
    ∃ w, TT.KWeakFree w ∧ ReturnsWK h w :=
  CurlbackTheory.free_real a.smooth a.symm a.driven.vacuum (fun t v => a.normal t v.2)
    (fun t v => a.wall (t, v))

end Cast

variable [CurlbackTheory] [TT.KTheory]

theorem Cast.projective (a : Cast 0 0 h) (t v) :
    cornerK h (t + K.pi, -v) = -cornerK h (t, v) := by
  obtain ⟨_, e, w⟩ := a.free
  have d := TT.KTheory.trace_projective (TT.KTheory.weak_chiral e) (t, v)
  rw [w.trace, w.trace] at d
  ext i j
  exact KC.ofK_injective (by rw [Matrix.neg_apply, KC.ofK_neg]; exact congrFun (congrFun d i) j)

theorem Cast.flat (a : Cast 0 0 h) (z : cornerK h = 0) : FlatSeed h := by
  obtain ⟨_, e, w⟩ := a.free
  obtain ⟨_, e', w'⟩ := Cast.zero.free
  have d := TT.KTheory.trace_inj_weak e e' (funext fun x => by
    rw [w.trace, w'.trace]
    change (cornerK h x).map _ = (cornerK 0 x).map _
    rw [z, corner_zero])
  intro x hx
  have hy := inside hx
  have l := w.weyl x hy
  have b : EE.Spot.linWeyl kBg 0 x = 0 := (EE.Spot.linWeyl_linear _).zero x
  rw [d (KESU.mapsTo_unstereo hy), ← w'.weyl x hy, b] at l
  funext i j k m
  exact KC.ofK_injective (congrFun (congrFun (congrFun (congrFun l i) j) k) m)

theorem Response.vanish (a : Response 0 0 p) : p = 0 := by
  obtain ⟨_, e, rfl⟩ := a
  funext ⟨t, v⟩
  have b := e.projective (t+K.pi) (-v)
  rw [e.projective t v, neg_neg, show - -v = v from Subtype.ext (neg_neg _), add_assoc, ← two_mul] at b
  exact sub_eq_zero.mpr b

theorem Response.unique {r r'} (a : Response f p r) (b : Response f p r') :
    r = r' := by
  have h := a.sub b
  rw [sub_self, sub_self] at h
  exact sub_eq_zero.mp h.vanish

end

/-! ## Covariance -/

section
omit [ZoomTheory]

namespace Bounce

variable (b : Bounce K)

theorem ball (r : ℝ) (x) : MapsTo b.pos (kBall r x) (kBall r (b.pos x)) := by
  rintro y ⟨p, hp, a⟩
  refine ⟨p, hp, ?_⟩
  change Price p (b.pos y - b.pos x)
  intro i
  cases i using Fin.cases
  · simpa [pos] using a 0
  · rename_i i
    simpa [pos, put_succ, space, ← mul_sub, tail] using
      (show Price 0 (b.parity K) from by unfold parity; split; exact Price.one.neg; exact Price.one).mul
        (show Price p (y i.succ - x i.succ) from a _)

theorem regular_pos (r) : RegularZ r b.pos kTube := by
  apply RegularZ.pi
  intro i
  cases i using Fin.cases
  · exact (RegularZ.id'.apply 0).add (.const _)
  · simp only [pos, put_succ]
    exact (RegularZ.const _).mul (RegularZ.id'.apply _)

theorem smooth_ten (a : SmoothZ h kTube) : SmoothZ (b.ten h) kTube := by
  obtain ⟨r, a⟩ := a
  have j := a.comp (b.regular_pos r) (fun _ => b.pos_tube) (fun _ _ => b.ball _ _)
  refine ⟨r, RegularZ.matrix fun i j' => ?_⟩
  simp only [ten_apply]
  exact (RegularZ.const _).mul (j.entry i j')

def action (x : KCyl) : KCyl :=
  (x.1 + b.time, ⟨b.space x.2.1, (b.space_dot _).trans x.2.2⟩)

theorem action_false (r t : K) (v) :
    (Bounce.mk r false).action (t, v) = (t + r, v) :=
  Prod.ext rfl (Subtype.ext (one_smul _ _))

theorem action_true (t : K) (v) :
    (Bounce.mk 0 true).action (t, v) = (t, -v) :=
  Prod.ext (add_zero _) (Subtype.ext (neg_one_smul _ _))

theorem atf_space (w A) : atf (b.space w) A = atf w (A : Collar.M3 K) := by
  simp only [atf, ATF.tang, Algebra.algebraMap_self]
  unfold space parity
  split <;> simp

theorem corner (h) : cornerK (b.ten h) = cornerK h ∘ b.action := by
  funext w
  simp only [cornerK, coef_ten, Function.comp_apply, action, atf_space]

theorem jump (h) : Echo.jump (b.ten h) = Echo.jump h ∘ b.action := by
  funext w
  simp only [Echo.jump, corner, Function.comp_apply, action]
  rw [add_right_comm]

end Bounce
end

section

variable [Collar.Theory]

theorem corner_congr (a : SmoothZ h kTube) (b : SmoothZ j kTube) (e : EqOn h j kTube) :
    cornerK h = cornerK j := by
  funext w
  simp only [cornerK, coef_tg]
  rw [packCoef_side w.2.2 (disk_nice a (wall_mem w)) (disk_nice b (wall_mem w))
    (Fan.in_tube.mono (fun _ hy => e hy))]

variable [WAction.Theory]

theorem Cast.bounce (a : Cast f p h) (b : Bounce K) :
    Cast (b.ten f) (p ∘ b.action) (b.ten h) where
  smooth := b.smooth_ten a.smooth
  symm x hx := b.symm_ten (a.symm _ (b.pos_tube hx))
  rim :=
    let ⟨_, u, r⟩ := a.rim
    ⟨_, u, fun x hx w => b.radial (r _ (b.pos_tube hx) ((b.z_pos x).trans_le w))⟩
  wall w := (b.wall_ten ..).trans (a.wall (b.action w))
  interior x hx := by
    have e := (b.z_pos x).trans_gt hx
    have m := b.dS_base hx.ne' (h := h)
      ⟨a.nice (inside e), ((nice_z _).eventually_pos e).mono (fun y hy =>
        a.symm y (inside hy))⟩
    change lin (b.ten h) x = b.ten (lin h) x at m
    rw [m, Bounce.ten, a.interior _ e, show kZ (b.pos x) = _ from b.z_pos x,
      Matrix.mul_smul, Matrix.smul_mul]; rfl

theorem Mold.bounce (a : Mold s f p h) (b : Bounce K)
    (c : ∀ x, s.Collar x → s.Collar (b.pos x)) :
    Mold s (b.ten f) (p ∘ b.action) (b.ten h) :=
  ⟨a.toCast.bounce b, fun x hx r => b.radial (a.trim _ (b.pos_tube hx) (c x r))⟩

theorem Response.bounce (a : Response f p q) (b : Bounce K) :
    Response (b.ten f) (p ∘ b.action) (q ∘ b.action) := by
  obtain ⟨_, a, rfl⟩ := a
  exact ⟨_, a.bounce b, b.jump _⟩

end

section

variable [Collar.Theory]

theorem Cast.wall_zero (a : Cast f 0 h) (hx : kZ x = 0) : h x = 0 := by
  have hw := z_eq_zero.mp hx
  let w : KCyl := (x 0, ⟨tail x, hw⟩)
  have p := (a.normal w.1 hw).packCoef_block hw
    ⟨a.nice (wall_mem w), Fan.in_tube.mono a.symm⟩ 0 (by decide)
  rw [packCoef_zero, coef_zero, a.wall w, Pi.zero_apply] at p
  change FG.box 0 (tail x) (h (pt 0 (x 0) (tail x))) = _ at p
  rw [pt_zero, put_tail] at p
  have b : block (0:K) 0 0 0 = 0 := by
    ext i j
    cases i using Fin.cases <;> cases j using Fin.cases <;>
      simp only [block_zero, block_succ, put_zero, put_succ] <;> rfl
  rw [← unpack_box zero_abs hw (h x), p, b]
  simp [unpack]

theorem Mold.seeded [FG.Theory] (a : Mold s 0 0 h) : Seeded s 0 h :=
  ⟨a.symm, a.trim, fun _ => a.toCast.wall_zero, fun _ => a.toCast.lin_eq (SmoothZ.const _)⟩

end

/-! ## Lab corner and momentum -/

open Wave Wave.Lab

theorem density_flat (v : KS2) (M B : Collar.M3 K) :
    atf v.1 (dWallDensity (tang 0 v.1) 0 M B) = atf v.1 B := by
  have hw : dWallDensity (tang 0 v.1) 0 M B = wallDensity (tang 0 v.1) B := by
    simp [dWallDensity, EE.raise, EE.pair]
  rw [hw]
  simp only [wallDensity, Trim.tang_det, rt_neg, rt_one, one_smul, EE.raise]
  let P := ATF.tang v.1
  let g := tang 0 v.1
  have s : P * P = P := ATF.tang_mul_tang v.2
  have e : g = P + P - 1 := by
    simp [g, P, ATF.tang, tang, Collar.proj, nn, Collar.co]
    abel
  have l : P * g = P := by rw [e, mul_sub, mul_one, mul_add, s]; abel
  have r : g * P = P := by rw [e, sub_mul, one_mul, add_mul, s]; abel
  have i : (tang 0 v.1)⁻¹ = g := Matrix.inv_eq_right_inv (show g * g = 1 by
    nth_rw 2 [e]
    rw [mul_sub, mul_add, r, mul_one, e]; abel)
  have b : gᵀ = g := by simp only [e, P, Matrix.transpose_sub, Matrix.transpose_add,
    Matrix.transpose_one, ATF.transpose_tang]
  have tg : ATF.tang (algebraMap K K ∘ v.1) = P := rfl
  have z : atf v.1 g = 0 := by
    rw [atf_eq_of_symm _ b]
    have t : P.trace = 2 := ATF.trace_tang v.2
    simp only [tg, l, s, t]; norm_num
  have c (D) : P * (g * D * g) * P = P * D * P := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, l, Matrix.mul_assoc, r]
  rw [i, sub_eq_add_neg, ← neg_smul, SmoothBranching.ADS.atf_add, SmoothBranching.ADS.atf_smul, z, smul_zero, add_zero]
  simp only [atf, Matrix.transpose_mul, b, ← Matrix.mul_assoc g Bᵀ g, tg,
    Matrix.mul_smul, Matrix.smul_mul, mul_add, add_mul, c]

variable [Loom]

abbrev Batch (s : Strip) (f : LabTen) (p : WallTen) (h : LabTen) : Prop :=
  ∀ θ, Mold s (f θ) (p θ) (h θ)

def rind (h : LabTen) : WallTen := fun θ => cornerK (h θ)

section
omit [ZoomTheory]

theorem rind_atf (h : LabTen) : ATFW (rind h) :=
  fun _ x =>
    let e := isATF_atf x.2.2 (FG.coef 3 (h _) x.1 x.2.1)
    ⟨e.1.transpose, e.2, e.1.trace⟩

theorem drive_plain (h : LabTen) (θ x) :
    dDrive 0 h θ x = wall (h θ) x.1 x.2.1 := by
  rw [dDrive, inert_zero_speed, Lab.coef]
  exact coef_zero

theorem smooth_fixed {h : LabTen} (a : SmoothT h kTube) (θ) : SmoothZ (h θ) kTube := by
  obtain ⟨r, b⟩ := a.smooth
  refine ⟨r, b.comp ((RegularZ.const θ).pair RegularZ.id')
    (fun _ hx => ⟨trivial, hx⟩) (fun x _ y e => ?_)⟩
  rw [kBall_prod]; exact ⟨mem_kBall, e⟩

theorem odd_value {p : WallTen} (e : OddW p) : oddW p = p := by
  funext θ ⟨t, v⟩
  rw [oddW, e, sub_neg_eq_add, ← two_smul K,
    inv_smul_smul₀ (by norm_num : (2 : K) ≠ 0)]

theorem stamp_plain (h : LabTen) : Lab.stamp 0 h = h := by
  funext θ x
  simp [Lab.stamp]

theorem linRes_plain (h : LabTen) (θ) :
    linRes 0 (bgT 0) h θ = dres (EE.Spot.vol kBg) kBg (h θ) := by
  funext x
  simp [linRes, stamped₂, Lab.unstamp, bg_plain]

end

variable {F H : LabTen} {Q : WallTen}

omit [ZoomTheory] in
theorem Batch.drive (a : Batch s F Q H) : dDrive 0 H = Q :=
  funext fun θ => funext fun x => (drive_plain ..).trans ((a θ).wall x)

variable [Collar.Theory]

theorem dmom_plain (h : LabTen) :
    dmom 0 (bgT 0) h = oddW (rind h) := by
  refine congrArg oddW (funext fun θ => funext fun x => ?_)
  rw [dDrive, coef3_bg, inert_zero_speed, inert_zero_speed, inert_zero_speed,
    Lab.coef, bg_plain, coef0_kBg x.1 x.2, Pi.zero_apply, Pi.zero_apply, density_flat]; rfl

omit [Collar.Theory] in
theorem ReadyH.batch (i : ReadyH s 0 H) (c : s.OK k) :
    Batch s (linRes 0 (bgT 0) H) (dDrive 0 H) H := by
  refine fun θ => ⟨⟨smooth_fixed i.smoothTube θ, Trim.shell_full ▸ i.symm θ,
    rim_of_trim c (i.radialCollar θ), fun _ => (drive_plain ..).symm, ?_⟩,
    i.radialCollar θ⟩
  intro x hx
  rw [linRes_plain, dres, stripM_of_ne hx.ne', show z = kZ from rfl,
    smul_inv_smul₀ (pow_ne_zero _ hx.ne'),
    lin, baseVol_eq_vol]; rfl

section

variable [FG.Theory] [KmanTheory]

theorem Batch.forced (a : Batch s F Q H) (b : SmoothT F kTube) :
    SameT (linRes 0 (bgT 0) H) F := by
  intro θ x hx
  rw [linRes_plain, (a θ).toCast.dres (smooth_fixed b θ) hx]

variable [Hyp.ZoomAPI]

theorem Batch.clean (a : Batch s F Q H) (b : SmoothT F kTube) :
    Lab.CleanVar 0 (bgT 0) H := by
  intro θ t v
  rw [stamp_plain, stamp_plain, bg_plain]
  exact (a θ).toCast.clean (smooth_fixed b θ) t v.2

theorem Batch.ready (a : Batch s F Q H) (b : SmoothT F kTube) (h : SmoothT H kTube)
    (d : DeckT H kTube) (e : InvtT H kTube) (w : SignalW Q) (c : s.OK k) (l : 0 ≤ k) :
    ReadyH s 0 H where
  toSmoothT := Trim.shell_full.symm ▸ h
  radii := ⟨le_rfl, one_pos⟩
  pos := (add_zero (1:K)).trans_gt one_pos
  symm θ := Trim.shell_full.symm ▸ (a θ).symm
  deck := Trim.shell_full.symm ▸ d
  invt := Trim.shell_full.symm ▸ e
  radial := ⟨_, lipRadius_range l, fun θ x hx =>
    (a θ).trim x (lip_shell_tube hx) (c.lip_collar hx)⟩
  coef1 := funext fun θ => funext fun x =>
    ((a θ).toCast.clean (smooth_fixed b θ) x.1 x.2.2).one
  atf := a.drive.symm ▸ w.atf
  odd := a.drive.symm ▸ w.odd
  radialCollar θ := (a θ).trim

end

/-! ## Sector generators -/

inductive Wrist
| tick
| flip

namespace Wrist

variable (b : Wrist)

def symmetry : Bounce K := match b with
| tick => .tick
| flip => .flipSpace

def delta : Phase := match b with
| tick => Phase.deck
| flip => 0

def ten (H : LabTen) : LabTen := fun θ => b.symmetry.ten (H (θ + b.delta))

def vec (Y : TField (KV 4)) : TField (KV 4) := fun θ => b.symmetry.vec (Y (θ + b.delta))

def wall (Q : WallTen) : WallTen := fun θ => Q (θ + b.delta) ∘ b.symmetry.action

omit [ZoomTheory] [Collar.Theory]

theorem wall_tick (θ t v) : tick.wall Q θ (t, v) = Q (θ + Phase.deck) (t+K.pi, v) :=
  congrArg _ (Bounce.action_false ..)

theorem wall_flip (θ t v) : flip.wall Q θ (t, v) = Q θ (t, -v) :=
  congrArg₂ Q (add_zero _) (Bounce.action_true ..)

theorem ten_fixed_iff : (∀ c : Wrist, SameT H (c.ten H)) ↔ DeckT H kTube ∧ InvtT H kTube :=
  ⟨fun u => ⟨Bounce.tick_iff.mpr (u tick), Bounce.flip_iff.mpr (u flip)⟩,
    fun a => fun | tick => Bounce.tick_iff.mp a.1 | flip => Bounce.flip_iff.mp a.2⟩

theorem ready_fixed (e : ReadyF F) : SameT F (b.ten F) :=
  ten_fixed_iff.mpr ⟨e.deck, e.invt⟩ b
theorem wall_fixed_iff : (∀ c : Wrist, c.wall Q = Q) ↔ DeckW Q ∧ InvtW Q := by
  constructor
  · intro h
    exact ⟨fun θ t v => by rw [← wall_tick (Q := Q), h], fun θ t v => by rw [← wall_flip (Q := Q), h]⟩
  rintro ⟨d, i⟩ (⟨⟩|⟨⟩) <;> funext θ ⟨t, v⟩
  · rw [wall_tick, d]
  · rw [wall_flip, i]

theorem signal_fixed (e : SignalW Q) : b.wall Q = Q :=
  wall_fixed_iff.mpr ⟨e.deck, e.invt⟩ b

theorem rind (H : LabTen) : Echo.rind (b.ten H) = b.wall (Echo.rind H) :=
  funext fun _ => b.symmetry.corner _

end Wrist

theorem rind_invt (n : SmoothT H kTube) (i : InvtT H kTube) : InvtW (rind H) := by
  have e : rind H = rind (Wrist.flip.ten H) :=
    funext fun θ => corner_congr (smooth_fixed n θ)
      (Bounce.flipSpace.smooth_ten (smooth_fixed n _)) (fun x => Bounce.flip_iff.mp i θ x)
  intro θ t v
  rw [← Wrist.wall_flip (Q := rind H), ← Wrist.rind, ← e]

omit [ZoomTheory] [Collar.Theory] in
theorem odd_of_invt (i : InvtW Q)
    (e : ∀ θ t v, Q θ (t + K.pi, -v) = -Q θ (t, v)) :
    OddW Q :=
  fun θ t v => (i θ _ v).symm.trans (e θ t v)

/-- Phase-by-phase response to the pair (bulk force, wall drive).
This characterizes q uniquely. -/
abbrev Answers (F : LabTen) (p q : WallTen) : Prop :=
  ∀ θ, Response (F θ) (p θ) (q θ)

section

variable [FG.Theory] [Hyp.ZoomAPI] [CurlbackTheory] [TT.KTheory]

theorem Batch.mom (a : Batch s 0 0 H) (n : SmoothT H kTube) (i : InvtT H kTube) :
    dmom 0 (bgT 0) H = rind H :=
  (dmom_plain H).trans (odd_value (odd_of_invt (rind_invt n i)
    (fun θ => (a θ).toCast.projective)))

variable {P Q' : WallTen}

theorem Answers.unique (a : Answers F P Q) (b : Answers F P Q') : Q = Q' :=
  funext fun θ => (a θ).unique (b θ)

theorem Answers.sector [WAction.Theory] (a : Answers F P Q) (d : ReadyF F) (i : SignalW P) :
    DeckW Q ∧ InvtW Q := by
  apply Wrist.wall_fixed_iff.mp
  intro b
  have g : Answers F (b.wall P) (b.wall Q) :=
    fun θ => ((a _).bounce b.symmetry).congr ((b.ready_fixed d).symm.eqOn θ)
  rw [b.signal_fixed i] at g
  exact Answers.unique g a

/-- When the answer is a corner of a free solution, projective parity
gives the required time oddness; we get a signal. -/
theorem Batch.answer_signal [WAction.Theory]
    (m : Batch s 0 0 H) (n : SmoothW (rind H))
    (a : Answers F P (rind H)) (d : ReadyF F) (i : SignalW P) :
    SignalW (rind H) :=
  let e := a.sector d i
  ⟨n, rind_atf H, odd_of_invt e.2 (fun θ => (m θ).toCast.projective), e.1, e.2⟩

end

/-! ## Reading off the obstruction -/

omit [Loom] in
theorem jump_of_increment (a : SmoothZ h kTube) (b : SmoothZ j kTube)
    (e : ∀ x ∈ kTube, h (put (x 0 + 2 * K.pi) (tail x)) = h x + j x) :
    jump h = cornerK j := by
  let c : Bounce K := ⟨2*K.pi, false⟩
  have g : EqOn (c.ten h) (h+j) kTube := by
    intro x hx
    simpa [c, Bounce.ten, Bounce.mat_false, Bounce.pos, Bounce.space, Bounce.parity] using e x hx
  have q := corner_congr (j := h+j) (c.smooth_ten a) (a.add b) g
  rw [corner_add a b, c.corner] at q
  funext ⟨t, v⟩
  have z := congrFun q (t, v)
  simp only [Function.comp_apply, c, Bounce.action_false, Pi.add_apply] at z
  exact (sub_eq_iff_eq_add.mpr (z.trans (add_comm ..)))

theorem jump_periodic (a : SmoothT H kTube) (θ) : jump (H θ) = 0 := by
  rw [jump_of_increment (j := 0) (smooth_fixed a θ) (SmoothZ.const _), corner_zero]
  intro x hx
  rw [Pi.zero_apply, add_zero]
  have g : ktx (x 0) (tail x) = x := put_tail x
  simpa only [mul_one, g] using! a.time θ (x 0) (tail x) (by rwa [g]) 1 IntK.one

theorem Batch.periodic (a : Batch s F Q H) (n : SmoothT H kTube) :
    Answers F Q 0 :=
  fun θ => ⟨_, (a θ).toCast, jump_periodic n θ⟩

end

/-! ## Making the obstruction on families

We start with a laying of wall data through the FG correction. Then
hatch a solution of the remaining equation. This gives a solution and
its increment, at once providing the obstruction and a way of attaining
momentum.
-/

open Filter Set ZoomCalc Wave Wave.Lab Ward

variable [Request] [Design] [Block] [Loom]

/-- The empty-space compatibility condition on a source. -/
def Compatible (f : LabTen) : Prop := SameT (divB 0 (bgT 0) f) 0

section
variable [LinearTheory]

theorem Compatible.zero : Compatible 0 :=
  fun θ _ hx => (divB_linear _ _ θ hx).zero

theorem Compatible.sub {f g} (i : Compatible f) (j : Compatible g)
    (a : SmoothT f kTube) (b : SmoothT g kTube) :
    Compatible (f - g) := by
  intro θ x hx
  rw [(divB_linear _ _ θ hx).sub a b, i θ x hx, j θ x hx, sub_self]; rfl

omit [LinearTheory] in
theorem plain_pos : 0 < 1 + (0 : Speed).d0 :=
  (add_zero (1:K)).trans_gt one_pos

theorem plain_fit : FitG 0 0 (bgT 0) := bg_fit plain_pos le_rfl one_pos

theorem plain_clean : Clean 0 (bgT 0) := bg_clean plain_pos

theorem Compatible.linRes [DetuneTheory] {h} (a : FitH 0 0 h) (c : CleanVar 0 (bgT 0) h) :
    Compatible (linRes 0 (bgT 0) h) :=
  fun θ x hx => let e := Trim.shell_full.symm ▸ hx
    DetuneTheory.div_linRes plain_fit a plain_clean c θ x e (bg_res plain_pos θ x e)

end

structure Rings (s : Strip) (f : LabTen) (p : WallTen) (u v : LabTen) : Prop where
  cast : Batch s f p u
  beat : Batch s 0 0 v
  smooth : SmoothZ (Function.uncurry u) (univ ×ˢ kTube)
  jump (θ) : Echo.jump (u θ) = rind v θ
  step (θ x) (hx : x ∈ kTube) :
    u θ (ktx (x 0 + 2*K.pi) (space x)) = u θ x + v θ x

theorem Rings.answers {s f p u v} (e : Rings s f p u v) :
    Answers f p (rind v) :=
  fun θ => ⟨_, (e.cast θ).toCast, e.jump θ⟩

set_option genSizeOf false in
set_option genInjectivity false in
/-- Driven linear solutions (`ringOut`) and increments (`beat`). When the
obstruction vanishes, these particular solutions are periodic. Their
increments are always periodic. No claim of sector symmetry of the metrics
here (we do have the symmetries of the corner of the increment). -/
class RingerTheory where
  ringOut : Strip → LabTen → WallTen → LabTen
  beat : Strip → LabTen → WallTen → LabTen
  sync {s f g p q θ φ} :
    EqOn (f θ) (g φ) kTube → p θ = q φ →
    ringOut s f p θ = ringOut s g q φ ∧ beat s f p θ = beat s g q φ
  rings {X R : Type} [Reps X R] {F : Family X} {w f p} :
    F.Valid → F.Source w f → (∀ a ∈ F.dom, Compatible (f a)) → F.Signal w p →
    let u a := ringOut (F.strip a) (f a) (p a)
    let v a := beat (F.strip a) (f a) (p a)
    (∀ a ∈ F.dom, Rings (F.strip a) (f a) (p a) (u a) (v a)) ∧
      F.Bulk (w - 4000 * F.k) v ∧
      F.Signal (w - 5000 * F.k) (fun a => rind (v a)) ∧
      ((∀ a ∈ F.dom, rind (v a) = 0) → F.Bulk (w - 4000 * F.k) u)

export RingerTheory (ringOut beat)

/-- Obstruction. -/
def reply [RingerTheory] (s : Strip) (f : LabTen) (p : WallTen) : WallTen :=
  rind (beat s f p)

variable {X R : Type} [Reps X R] {F : Family X} {w : ℝ}

/-! ## Canonical extension

For compatibility of recipes between solver runs it is convenient
to choose the same extension when inputs agree on the closed disk.
-/

section
variable {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]

def cloak (u : TField A) : TField A :=
  fun θ => kExtend (kTube.indicator (u θ))

theorem cloak_same (u : TField A) : SameT (cloak u) u := by
  intro θ x hx; rw [cloak, kExtend_of_mem _ hx, indicator_of_mem hx]

theorem cloak_congr {u v : TField A} {θ φ} (e : EqOn (u θ) (v φ) kTube) :
    cloak u θ = cloak v φ := by
  refine congrArg kExtend (funext fun x => ?_)
  by_cases h : x ∈ kTube
  · rw [indicator_of_mem h, indicator_of_mem h, e h]
  · rw [indicator_of_notMem h, indicator_of_notMem h]

theorem Family.Bulk.cloak [PhasePaletteTheory] {u : X → TField A} (a : F.Bulk w u) (d : F.Valid) :
    F.Bulk w (fun x => Echo.cloak (u x)) := by
  refine kExtend_limit d (fun _ => ⟨_, a, fun _ _ _ _ hx => ?_⟩)
  rw [indicator_of_mem hx, sub_self]
  exact Price.zero

end

section
variable [Cal.ZoomTheory] [KmanTheory]

omit [Loom] in
theorem diverge_eq {f g} (a : SmoothZ f kTube) (b : SmoothZ g kTube) (e : EqOn f g kTube) :
    EqOn (Diverge f) (Diverge g) kTube :=
  fun _ hx => WAction.divB_congr (disk_nice a hx) (tube_eq hx (Hatch.smooth_hol a hx)
    (Hatch.smooth_hol b hx) (Eventually.of_forall (fun _ hy => e hy)))

theorem Compatible.license {f} (i : Compatible f) (m : ReadyF f) (a : SmoothT f kTube)
    (b : SmoothT (cloak f) kTube) (θ) : Licensed (cloak f θ) :=
  fun x hx => by
    have e := (cloak_same f).eqOn θ
    rw [e hx, diverge_eq (smooth_fixed b θ) (smooth_fixed a θ) e hx, ← divB_plain]
    exact ⟨m.symm θ x hx, i θ x hx⟩

end

theorem Family.Valid.cold (d : F.Valid) : F.Cool 0 := ⟨d, .const Price.zero⟩

namespace Ringing

def start (s : Strip) (p : WallTen) : LabTen :=
  dsnap s 0 (bgT 0) (lay s 0 p)

def target (s : Strip) (f : LabTen) (p : WallTen) : LabTen :=
  cloak (f - linRes 0 (bgT 0) (start s p))

section

variable {s : Strip} {f g : LabTen} {p q : WallTen} {θ φ : Phase}

theorem start_sync (s : Strip) (e : p θ = q φ) :
    start s p θ = start s q φ := by
  have h : lay s 0 p θ = lay s 0 q φ := by funext x; rw [lay, lay, e]
  change dsnap s 0 _ _ θ = dsnap s 0 _ _ φ
  funext x
  rw [dsnap, dsnap]
  simp only [Pi.add_apply, h]
  refine congrArg₂ (·+·) (congrArg₂ (·+·) rfl ?_) ?_
  · rw [lay, lay, dFix2, dFix2]
    simp only [show Speed.ν 0 = 0 from rfl, smul_zero, sub_zero, stamp_plain, bg_plain, h]
  · rw [lay, lay, dFix3, dFix3]
    simp only [show Speed.ν 0 = 0 from rfl, smul_zero, sub_zero, stamp_plain, bg_plain, h]

theorem target_sync (e : p θ = q φ) (d : EqOn (f θ) (g φ) kTube) :
    target s f p θ = target s g q φ := by
  refine cloak_congr ?_
  intro x hx
  simp only [Pi.sub_apply, linRes_plain, start_sync s e, d hx]

end

variable [PhasePaletteTheory] [LinearTheory] [Box.StepTheory] [PaletteTheory]
  [ArcTheory] [KmanTheory] [Cal.ZoomTheory] [Collar.Theory] [FG.FixTheory] [FG.Theory]
  [WAction.Theory] [DetuneTheory]

theorem started (d : F.Valid) {p} (m : F.Signal w p) :
    let u a := start (F.strip a) (p a)
    let l a := linRes 0 (bgT 0) (u a)
    F.Bulk (w-22*F.k) u ∧ F.Source (w-22*F.k) l ∧
      ∀ a ∈ F.dom, Compatible (l a) ∧ Batch (F.strip a) (l a) (p a) (u a) := by
  have b := m.lay d
  have j := (d.cold.bg _).dsnap d.cold b
  have c a (ha : a ∈ F.dom) : CleanVar 0 (bgT 0) (start (F.strip a) (p a)) := by
    have w := cleanVar_dsnap (d.plan a ha).strip plain_fit Price.zero (b.ready a ha).toFitH
    rw [snap_clean _ 0 plain_clean] at w
    exact w
  refine ⟨j.bulk.mono (by linarith only [d.cold.cost]),
    ((d.cold.bg F.k).linRes d d.cold.speed d.cold.cost (fun _ _ => plain_clean) j c).mono
      (by linarith only), ?_⟩
  intro a ha
  have h := j.ready a ha
  have ok : (F.strip a).OK F.k := (d.plan a ha).strip
  have t : ReadyH (F.strip a) 0 (start (F.strip a) (p a)) := h
  have w := t.batch ok
  rw [start, dDrive_dsnap (σ := 0) ok (b.ready a ha).toFitH, drive_lay_start ok] at w
  exact ⟨.linRes h.toFitH (c a ha), w⟩

end Ringing

open Ringing

@[instance_reducible] def makeRinger
    [PhasePaletteTheory] [LinearTheory] [Box.StepTheory] [PaletteTheory]
    [ArcTheory] [KmanTheory] [Cal.ZoomTheory] [Collar.Theory] [FG.FixTheory] [FG.Theory]
    [WAction.Theory] [DetuneTheory] [Hyp.ZoomAPI] [CurlbackTheory] [TT.KTheory]
    [HatchTheory] : RingerTheory where
  ringOut s f p := start s p + (fun θ => hatch s (target s f p θ))
  beat s f p := fun θ => (2*K.pi) • wing s (target s f p θ)
  sync {s f g p q θ φ} d e := by
    rw [Pi.add_apply, Pi.add_apply, start_sync s e, target_sync e d]
    exact ⟨rfl, rfl⟩
  rings {X R} _ {F w f p} d b i m := by
    intro u v
    have cost := d.cold.cost
    obtain ⟨o, l, e⟩ := started d m
    have err := (b.mono (show w-22*F.k ≤ w by linarith only [cost])).sub l
    have t := err.bulk.cloak d
    let z a := target (F.strip a) (f a) (p a)
    have c a (ha : a ∈ F.dom) := (i a ha).sub (e a ha).1
      (b.bulk.bulk a ha).smoothT (l.bulk.bulk a ha).smoothT
    obtain ⟨n, h⟩ := hatches (f := z) d t (fun a ha => (c a ha).license
      (err.ready a ha) (err.bulk.bulk a ha).smoothT (t.bulk a ha).smoothT)
    let r a θ := wing (F.strip a) (z a θ)
    have sum : F.Secular (w-4000*F.k) u r := by
      simpa only [zero_add] using! ((o.stationary.mono (by linarith only [cost])).add n).mono
        (show w-4000*F.k ≤ _ by linarith only [cost])
    have price : Price 0 (2*K.pi) := ((Price.ofNat 2).mul (Price.real _)).mono (by norm_num)
    have bulk : F.Bulk (w-4000*F.k) v := (sum.slope.const_smul price).mono (by rw [zero_add])
    have ok a (ha : a ∈ F.dom) : (F.strip a).OK F.k := (d.plan a ha).strip
    have free a (ha : a ∈ F.dom) θ : Mold (F.strip a) 0 0 (r a θ) :=
      (h a ha θ).homogeneous.mold (smooth_fixed (sum.slope.bulk a ha).smoothT θ) (ok a ha)
    have rings a (ha : a ∈ F.dom) :
        Rings (F.strip a) (f a) (p a) (u a) (v a) := by
      have beat : Batch (F.strip a) 0 0 (v a) :=
        fun θ => by simpa only [smul_zero] using! (free a ha θ).smul (2*K.pi)
      refine ⟨?_, beat, (sum.regularZ ha).smoothZ, fun θ =>
        jump_of_increment (sum.fixed ha θ).smoothZ (beat θ).smooth (fun _ => sum.step ha θ),
        fun θ _ => sum.step ha θ⟩
      intro θ
      have j := (h a ha θ).seeded.mold (n.fixed ha θ).smoothZ (ok a ha)
      simpa only [Pi.sub_apply, add_sub_cancel, add_zero] using!
        ((e a ha).2 θ).add (j.congr ((cloak_same _).eqOn θ))
    refine ⟨rings, bulk, ?_, ?_⟩
    · have face := ((bulk.coef d 3).angular d).mono
        (show w-5000*F.k ≤ _ by push_cast; linarith only [cost])
      exact ⟨fun a ha => (rings a ha).beat.answer_signal (face.face a ha).smoothW
        (rings a ha).answers (b.ready a ha) (m.signal a ha), face⟩
    · intro q
      refine sum.start.congr d ?_
      intro a ha θ x _
      have z : cornerK ((2*K.pi) • r a θ) = 0 := congrFun (q a ha) θ
      rw [corner_smul (free a ha θ).smooth] at z
      have l := (smul_eq_zero.mp z).resolve_left
        (mul_ne_zero (by norm_num) K.pi_pos.ne')
      have b : r a θ = 0 := (h a ha θ).selected ((free a ha θ).toCast.flat l)
      rw [intercept, b, Pi.zero_apply, smul_zero, sub_zero]

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Echo.makeRinger

/-! ## Pure driving response -/

variable [RingerTheory]

/-- Linear drive to response map at the empty background. -/
def peal (s : Strip) : WallTen → WallTen := reply s 0

theorem reply_sync {s : Strip} {f g : LabTen} {p q : WallTen} {θ φ}
    (d : EqOn (f θ) (g φ) kTube) (e : p θ = q φ) :
    reply s f p θ = reply s g q φ :=
  congrArg cornerK (RingerTheory.sync d e).2

theorem peal_sync {s : Strip} {p q : WallTen} {θ φ} (e : p θ = q φ) :
    peal s p θ = peal s q φ := reply_sync (fun _ _ => rfl) e

theorem Family.Signal.reply {f p} (m : F.Signal w p) (d : F.Valid)
    (b : F.Source w f) (i : ∀ a ∈ F.dom, Compatible (f a)) :
    F.Signal (w-5000*F.k) (fun a => Echo.reply (F.strip a) (f a) (p a)) :=
  (RingerTheory.rings d b i m).2.2.1

theorem Plan.Signal.rings {P : Plan} {k f p} (m : P.Signal k w p) (d : P.Valid k)
    (b : P.Source k w f) (i : Compatible f) :
    Rings P.s f p (ringOut P.s f p) (beat P.s f p) :=
  (RingerTheory.rings (Family.valid_singleton.mpr d) b.single
    (fun _ _ => i) m.single).1 () (mem_univ _)

variable [PhasePaletteTheory] [LinearTheory]

theorem Family.Signal.peal {p} (m : F.Signal w p) (d : F.Valid) :
    F.Signal (w-5000*F.k) (fun a => Echo.peal (F.strip a) (p a)) :=
  m.reply d .zero (fun _ _ => Compatible.zero)

namespace Plan

variable {P : Plan} {k z : ℝ} {f : LabTen} {p q : WallTen}

theorem Signal.peal (m : P.Signal k w p) (d : P.Valid k) :
    P.Signal k (w-5000*k) (Echo.peal P.s p) :=
  (m.single.peal (Family.valid_singleton.mpr d)).eval () (mem_univ _)

theorem Signal.responds (m : P.Signal k w p) (d : P.Valid k) :
    Answers 0 p (Echo.peal P.s p) :=
  (m.rings d .zero Compatible.zero).answers

variable [Cal.ZoomTheory] [Collar.Theory] [FG.Theory] [Hyp.ZoomAPI] [CurlbackTheory] [TT.KTheory]

theorem peal_zero (d : P.Valid k) : peal P.s 0 = 0 :=
  ((Signal.zero (w := 0)).responds d).unique (fun _ => Response.zero)

theorem peal_sub (d : P.Valid k) (m : P.Signal k w p) (n : P.Signal k z q) :
    peal P.s (p-q) = peal P.s p - peal P.s q := by
  apply (((m.mono (min_le_left w z)).sub (n.mono (min_le_right w z))).responds d).unique
  intro θ
  simpa only [Pi.zero_apply, sub_self] using! (m.responds d θ).sub (n.responds d θ)

theorem reply_split (d : P.Valid k) (b : P.Source k w f) (i : Compatible f)
    (m : P.Signal k w p) :
    reply P.s f p = reply P.s f 0 + peal P.s p := by
  apply (m.rings d b i).answers.unique
  intro θ
  simpa only [Pi.zero_apply, add_zero, zero_add] using!
    (Signal.zero.rings d b i).answers θ |>.add (m.responds d θ)

end Plan

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Echo
