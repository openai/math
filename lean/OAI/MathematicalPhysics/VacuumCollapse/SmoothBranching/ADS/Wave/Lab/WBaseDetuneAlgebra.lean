module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Collar.CommonEmptyGeoShiftAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.EE.Field
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Lab.WBaseDetuneLinearAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WaveWBaseDetuneStencil
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Lab.WBaseDetuneSync
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WaveWBaseActionFGTheory

/-!
# Affine structure and change of frame

The non-integral parts of `LinearTheory`:

* Affine structure, linearity of operators.
* Change between inertial and lab coframes (tensor slot action
  intertwines FG packing; no change of argument).
* Vacuum properties of the tilted background, via
  `Collar.ShiftAPI` and `FG.Theory`.

In the linearity assertions, once affine data hypotheses are supplied,
mostly only local regularity is used.

Internal lemmas in `Lab.Brush`. Also:
`SmoothT.patchZ_stamp`, `SmoothT.nice_stamp`;
`dN_linear`, `dB_linear`, `dS_linear` (like `divB_linear`).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Lab

set_option autoImplicit false

public section
open scoped ZPatch

section

open ZoomCalc Ext
open scoped Matrix ZFast

section

variable [Request] [Design] [Block] [Loom]
variable {U : Set (KV 4)} {x : KV 4} {A T : Type} [Reps A T] [Arcs A]

theorem FitG.wall_smooth {σ R g} (hg : FitG σ R g) : SmoothT g (shell 1 1) :=
  hg.toSmoothT.mono fun _ hx => ⟨hg.radii.2.le.trans hx.1, hx.2⟩

theorem SmoothT.patchZ {f : TField A} (h : SmoothT f U) :
    PatchZ (Function.uncurry f) (Set.univ ×ˢ U) :=
  h.smooth.patchZ

theorem SmoothW.patchZ {f : WField A} (h : SmoothW f) :
    PatchZ (Function.uncurry f) Set.univ :=
  h.smooth.patchZ

variable [TorusTheory] [GenericTheory]

theorem SmoothT.patchZ_stamp {f : TField A} (h : SmoothT f U) (ν θ : Phase) :
    PatchZ (stamp ν f θ) U := by
  unfold stamp
  zpatch [h.patchZ]
  exact fun _ hx => ⟨trivial,hx⟩

theorem SmoothT.nice_stamp {g : LabTen} (h : SmoothT g U) (ν θ : Phase) (hx : x ∈ U) :
    Cal.niceM (stamp ν g θ) x :=
  Cal.niceM_zoom.mpr ((h.patchZ_stamp ν θ).holAt hx)

theorem SmoothT.nice {g : LabTen} (h : SmoothT g U) (θ : Phase) (hx : x ∈ U) :
    Cal.niceM (g θ) x := by
  simpa only [stamp_zero_phase] using h.nice_stamp 0 θ hx

end

-- Consistent hypothesis set for internal lemmas of the construction.

set_option linter.unusedSectionVars false

namespace Brush

section

variable [Request] [Design] [Block] [Loom]
variable [Cal.ZoomTheory] [Collar.Theory] [GenericTheory] [TorusTheory]

theorem coef_linear (n : ℕ) :
    LinearHere (fun h => SmoothT h (shell 1 1)) (coef n) where
  contains_zero := .zero
  contains_neg h := h.neg
  add h j := by
    funext θ p
    have e := shell_wall le_rfl p.1 p.2
    exact FG.coef_add (h.nice θ e) (j.nice θ e) n
  smul h c := by
    funext θ p
    exact FG.coef_smul (h.nice θ (shell_wall le_rfl p.1 p.2)) c n

theorem dDrive_add (σ : Speed) (h j : LabTen) :
    dDrive σ (h+j) = dDrive σ h + dDrive σ j := by
  funext θ p
  simp only [Pi.add_apply, dDrive, inert, coef, FG.coef, Cal.coeffM_zero,
    FG.gamma, FG.pack_add, Matrix.submatrix_add, mul_add, add_mul]

theorem dDrive_smul (σ : Speed) (h : LabTen) (c : K) :
    dDrive σ (c • h) = c • dDrive σ h := by
  funext θ p
  simp only [Pi.smul_apply, dDrive, inert, coef, FG.coef, Cal.coeffM_zero,
    FG.gamma, FG.pack_smul, Matrix.submatrix_smul, mul_smul_comm, smul_mul_assoc]

variable {σ : Speed} {g h j : LabTen} {R : K} {a b : WallTen}

theorem drive_add_var (σ : Speed) (g h : LabTen) :
    drive σ (g+h) = drive σ g + dDrive σ h := by
  funext θ p
  simp only [drive, dDrive_add, Pi.add_apply]
  rw [add_sub_right_comm]

theorem atf_add (ha : ATFW a) (hb : ATFW b) : ATFW (a+b) := by
  intro θ x
  obtain ⟨u,v,w⟩ := ha θ x
  obtain ⟨u',v',w'⟩ := hb θ x
  simp only [Pi.add_apply, Matrix.add_mulVec, Matrix.trace_add, v,v',w,w', add_zero]
  exact ⟨u.add u',trivial,trivial⟩

theorem atf_smul (ha : ATFW a) (c : K) : ATFW (c • a) := by
  intro θ x
  obtain ⟨u,v,w⟩ := ha θ x
  simp only [Pi.smul_apply, Matrix.smul_mulVec, Matrix.trace_smul, v,w, smul_zero]
  exact ⟨u.smul c,trivial,trivial⟩

theorem atf_sub (ha : ATFW a) (hb : ATFW b) : ATFW (a-b) := by
  rw [sub_eq_add_neg, ← neg_one_smul K b]
  exact atf_add ha (atf_smul hb _)

theorem odd_add (ha : OddW a) (hb : OddW b) : OddW (a+b) := by
  intro θ t x
  simp only [Pi.add_apply, ha θ t x, hb θ t x, neg_add]

theorem odd_smul (ha : OddW a) (c : K) : OddW (c • a) := by
  intro θ t x
  simp only [Pi.smul_apply, ha θ t x, smul_neg]

theorem odd_sub (ha : OddW a) (hb : OddW b) : OddW (a-b) := by
  rw [sub_eq_add_neg, ← neg_one_smul K b]
  exact odd_add ha (odd_smul hb _)

theorem radial_add_var {u : K} (hg : radial g u) (hh : radialVar h u) :
    radial (g+h) u := by
  intro θ x hx
  unfold FG.Radial FG.RadialVar
  rw [Pi.add_apply, add_sub_right_comm, Pi.add_apply, Matrix.add_mulVec,
    hg θ x hx, hh θ x hx, add_zero]

theorem radialVar_smul {u : K} (hh : radialVar h u) (c : K) :
    radialVar (c • h) u := by
  intro θ x hx
  unfold FG.RadialVar
  rw [Pi.smul_apply, Pi.smul_apply, Matrix.smul_mulVec,
    hh θ x hx, smul_zero]

theorem max_collar {u v : K} (hu : u ∈ Set.Ioo R 1) (hv : v ∈ Set.Ioo R 1) :
    max u v ∈ Set.Ioo R 1 :=
  ⟨hu.1.trans_le (le_max_left ..), max_lt hu.2 hv.2⟩

theorem shell_left {u v : K} {x} (h : x ∈ shell (max u v) 1) : x ∈ shell u 1 :=
  ⟨(le_max_left ..).trans h.1,h.2⟩

theorem shell_right {u v : K} {x} (h : x ∈ shell (max u v) 1) : x ∈ shell v 1 :=
  ⟨(le_max_right ..).trans h.1,h.2⟩

theorem add_var (hg : FitG σ R g) (hh : FitH σ R h)
    (det : ∀ θ x, x ∈ shell R 1 → ((g+h) θ x).det ≠ 0)
    (time : timelike R (g+h)) :
    FitG σ R (g+h) where
  toSmoothT := hg.toSmoothT.add hh.toSmoothT
  radii := hg.radii
  pos := hg.pos
  symm θ x hx := (hg.symm θ x hx).add (hh.symm θ x hx)
  det := det
  timelike := time
  deck θ t x hx := congrArg₂ (· + ·) (hg.deck θ t x hx) (hh.deck θ t x hx)
  invt θ t x hx := by
    simp only [Pi.add_apply, hg.invt θ t x hx, hh.invt θ t x hx, mul_add, add_mul]
  radial :=
    let ⟨_,hu,p⟩ := hg.radial
    let ⟨_,hv,q⟩ := hh.radial
    ⟨_, max_collar hu hv, radial_add_var (fun _ _ hx => p _ _ (shell_left hx))
      (fun _ _ hx => q _ _ (shell_right hx))⟩
  coef1 := by
    rw [(coef_linear 1).add hg.wall_smooth hh.wall_smooth, hg.coef1, hh.coef1, add_zero]
  atf := by rw [drive_add_var]; exact atf_add hg.atf hh.atf
  odd := by rw [drive_add_var]; exact odd_add hg.odd hh.odd

theorem sub_wall (σ : Speed) (g h : LabTen) :
    dDrive σ (g-h) = drive σ g - drive σ h := by
  rw [eq_sub_iff_add_eq, add_comm, ← drive_add_var, add_sub_cancel]

theorem sub_field (hg : FitG σ R g) (hh : FitG σ R h) : FitH σ R (g-h) where
  toSmoothT := hg.toSmoothT.sub hh.toSmoothT
  radii := hg.radii
  pos := hg.pos
  symm θ x hx := (hg.symm θ x hx).sub (hh.symm θ x hx)
  deck θ t x hx := congrArg₂ (· - ·) (hg.deck θ t x hx) (hh.deck θ t x hx)
  invt θ t x hx := by
    simp only [Pi.sub_apply, hg.invt θ t x hx, hh.invt θ t x hx, mul_sub, sub_mul]
  radial := by
    obtain ⟨_,hu,p⟩ := hg.radial
    obtain ⟨_,hv,q⟩ := hh.radial
    refine ⟨_,max_collar hu hv,?_⟩
    intro θ x hx
    have a := p θ x (shell_left hx)
    have b := q θ x (shell_right hx)
    unfold FG.Radial FG.RadialVar at a b
    unfold FG.RadialVar
    rw [Pi.sub_apply, ← sub_sub_sub_cancel_right (g θ) (h θ) (FG.base K), Pi.sub_apply,
      Matrix.sub_mulVec, a, b, sub_zero]
  coef1 := by
    rw [(coef_linear 1).sub hg.wall_smooth hh.wall_smooth, hg.coef1, hh.coef1, sub_zero]
  atf := by rw [sub_wall]; exact atf_sub hg.atf hh.atf
  odd := by rw [sub_wall]; exact odd_sub hg.odd hh.odd

theorem var_add (hg : FitH σ R g) (hh : FitH σ R h) : FitH σ R (g+h) where
  toSmoothT := hg.toSmoothT.add hh.toSmoothT
  radii := hg.radii
  pos := hg.pos
  symm θ x hx := (hg.symm θ x hx).add (hh.symm θ x hx)
  deck θ t x hx := congrArg₂ (· + ·) (hg.deck θ t x hx) (hh.deck θ t x hx)
  invt θ t x hx := by
    simp only [Pi.add_apply, hg.invt θ t x hx, hh.invt θ t x hx, mul_add, add_mul]
  radial := by
    obtain ⟨_,hu,p⟩ := hg.radial
    obtain ⟨_,hv,q⟩ := hh.radial
    refine ⟨_,max_collar hu hv,?_⟩
    intro θ x hx
    unfold FG.RadialVar
    rw [Pi.add_apply, Pi.add_apply, Matrix.add_mulVec,
        p _ _ (shell_left hx), q _ _ (shell_right hx), add_zero]
  coef1 := by
    rw [(coef_linear 1).add hg.wall_smooth hh.wall_smooth, hg.coef1, hh.coef1, add_zero]
  atf := by rw [dDrive_add]; exact atf_add hg.atf hh.atf
  odd := by rw [dDrive_add]; exact odd_add hg.odd hh.odd

theorem var_smul (hg : FitH σ R g) (c : K) : FitH σ R (c • g) where
  toSmoothT := hg.toSmoothT.smul c
  radii := hg.radii
  pos := hg.pos
  symm θ x hx := (hg.symm θ x hx).smul c
  deck θ t x hx := congrArg (c • ·) (hg.deck θ t x hx)
  invt θ t x hx := by
    simp only [Pi.smul_apply, hg.invt θ t x hx, mul_smul_comm, smul_mul_assoc]
  radial := let ⟨_,hu,p⟩ := hg.radial; ⟨_,hu,radialVar_smul p c⟩
  coef1 := by rw [(coef_linear 1).smul hg.wall_smooth, hg.coef1, smul_zero]
  atf := by rw [dDrive_smul]; exact atf_smul hg.atf _
  odd := by rw [dDrive_smul]; exact odd_smul hg.odd _

end

/-! ## Linearized FG conditions -/

section

open Ext.EE.Spot

variable [Zoom] [Cal.ZoomTheory] [Collar.Theory]
variable {g h j : FG.Disk K K} {t : K} {w : KV 3}

theorem wall_add :
    FG.wall (h+j) t w = FG.wall h t w + FG.wall j t w := by
  simp only [FG.wall, FG.gamma, FG.pack_add, Matrix.submatrix_add, Pi.add_apply]

theorem wall_smul (c : K) :
    FG.wall (c • h) t w = c • FG.wall h t w := by
  simp only [FG.wall, FG.gamma, FG.pack_smul, Matrix.submatrix_smul, Pi.smul_apply]

variable (w1 : w ⬝ᵥ w = 1)
variable (hh : Cal.niceM h (Collar.put t w)) (hj : Cal.niceM j (Collar.put t w))

include w1 hh

include hj in
theorem target_add (b : FG.Wall K K) :
    FG.dTarget b (FG.wall (h+j)) t w =
    FG.dTarget b (FG.wall h) t w + FG.dTarget b (FG.wall j) t w := by
  have p : FG.patch (FG.wall (h+j)) t =
      fun v => FG.patch (FG.wall h) t v + FG.patch (FG.wall j) t v := by
    funext v
    simp only [FG.patch, wall_add, mul_add, add_mul]
  have h₁ := (FG.nice_patch w1 (FG.nice_wall hh)).space
  have h₂ := (FG.nice_patch w1 (FG.nice_wall hj)).space
  unfold FG.dTarget FG.dNegSch
  rw [p, (linRicci_linear _).add h₁ h₂, (linScalar_linear _).add h₁ h₂]
  rw [add_div, add_smul, smul_add]
  abel

theorem target_smul (b : FG.Wall K K) (c : K) :
    FG.dTarget b (FG.wall (c • h)) t w =
    c • FG.dTarget b (FG.wall h) t w := by
  have p : FG.patch (FG.wall (c • h)) t =
      fun v => c • FG.patch (FG.wall h) t v := by
    funext v
    simp only [FG.patch, wall_smul, mul_smul_comm, smul_mul_assoc]
  have h₁ := (FG.nice_patch w1 (FG.nice_wall hh)).space
  unfold FG.dTarget FG.dNegSch
  rw [p, (linRicci_linear _).smul c h₁, (linScalar_linear _).smul c h₁]
  rw [smul_add, smul_add, smul_neg, smul_eq_mul, mul_div_assoc, mul_smul, smul_comm _ c]

include hj in
theorem fg_add (a : FG.CleanVar g h t w) (b : FG.CleanVar g j t w) :
    FG.CleanVar g (h+j) t w where
  one := by rw [FG.coef_add hh hj, a.one, b.one, add_zero]
  two := by rw [FG.coef_add hh hj, target_add w1 hh hj, a.two, b.two]
  tf := by
    rw [wall_add, FG.coef_add hh hj, (EE.linInv_linear _).map_add, EE.pair_add, EE.add_pair,
      add_add_add_comm, a.tf, b.tf, add_zero]

theorem fg_smul (a : FG.CleanVar g h t w) (c : K) :
    FG.CleanVar g (c • h) t w where
  one := by rw [FG.coef_smul hh, a.one, smul_zero]
  two := by rw [FG.coef_smul hh, target_smul w1 hh, a.two]
  tf := by
    rw [wall_smul, FG.coef_smul hh, (EE.linInv_linear _).map_smul, EE.pair_smul,
      EE.smul_pair, ← mul_add, a.tf, mul_zero]

omit hh in
theorem fg_zero : FG.CleanVar g 0 t w := by
  have h : Cal.niceM (0 : FG.Disk K K) (Collar.put t w) := fun _ _ => Cal.nice_const _
  rw [← smul_zero (0 : K)]
  exact {
    one := by rw [FG.coef_smul h, zero_smul]
    two := by rw [FG.coef_smul h, target_smul w1 h, zero_smul, zero_smul]
    tf := by
      rw [wall_smul, FG.coef_smul h, (EE.linInv_linear _).map_smul, EE.pair_smul,
        EE.smul_pair, zero_mul, zero_mul, add_zero]
  }

end

section
variable [Request] [Design] [Block] [Loom] [Cal.ZoomTheory] [Collar.Theory]

theorem clean_zero (ν : Phase) (g : LabTen) : CleanVar ν g 0 :=
  fun _ _ v => fg_zero v.property

variable [GenericTheory] [TorusTheory]
variable {ν : Phase} {g h j : LabTen}

theorem clean_add (hh : SmoothT h (shell 1 1)) (hj : SmoothT j (shell 1 1))
    (a : CleanVar ν g h) (b : CleanVar ν g j) : CleanVar ν g (h+j) :=
  fun θ t v =>
    let e := shell_wall le_rfl t v
    fg_add v.property (hh.nice_stamp ν θ e) (hj.nice_stamp ν θ e) (a θ t v) (b θ t v)

theorem clean_smul (hh : SmoothT h (shell 1 1))
    (a : CleanVar ν g h) (c : K) : CleanVar ν g (c • h) :=
  fun θ t v => fg_smul v.property (hh.nice_stamp ν θ (shell_wall le_rfl t v)) (a θ t v) c

end

/-! ## Wall momentum -/

section

variable [Zoom] (γ B h j b c : KMat 3 3)

theorem density_add :
    wallDensity γ (b+c) = wallDensity γ b + wallDensity γ c := by
  dsimp only [wallDensity]
  rw [EE.raise_add, EE.pair_add, add_smul, add_sub_add_comm, smul_add]

theorem density_smul (r : K) :
    wallDensity γ (r • b) = r • wallDensity γ b := by
  dsimp only [wallDensity]
  rw [EE.raise_smul, EE.pair_smul, mul_smul, ← smul_sub, smul_comm _ r]

theorem dDensity_add :
    dWallDensity γ B (h+j) (b+c) =
      dWallDensity γ B h b + dWallDensity γ B j c := by
  dsimp only [dWallDensity]
  rw [density_add, (EE.linVol_linear ..).map_add, (EE.linInv_linear ..).map_add,
    EE.add_pair]
  simp only [add_smul, smul_add, mul_add, add_mul, smul_sub]
  abel

theorem dDensity_smul (r : K) :
    dWallDensity γ B (r • h) (r • b) =
      r • dWallDensity γ B h b := by
  dsimp only [dWallDensity]
  rw [density_smul, (EE.linVol_linear ..).map_smul, (EE.linInv_linear ..).map_smul,
    EE.smul_pair, smul_mul_assoc, smul_mul_assoc, mul_smul_comm]
  rw [smul_eq_mul, mul_smul, mul_smul, smul_comm (EE.pair _ _) r]
  simp only [← smul_add, ← smul_sub, smul_comm _ r]

end

section

variable [Request] [Design] [Block] [Loom]
variable [Cal.ZoomTheory] [Collar.Theory] [GenericTheory] [TorusTheory]

theorem inert_add (σ : Speed) (a b : WallTen) :
    inert σ (a+b) = inert σ a + inert σ b := by
  funext θ x
  simp only [Pi.add_apply, inert, mul_add, add_mul]

theorem inert_smul (σ : Speed) (a : WallTen) (r : K) :
    inert σ (r • a) = r • inert σ a := by
  funext θ x
  simp only [Pi.smul_apply, inert, mul_smul_comm, smul_mul_assoc]

theorem oddW_add (a b : WallTen) : oddW (a+b) = oddW a + oddW b := by
  funext θ x
  simp only [Pi.add_apply, oddW]
  rw [add_sub_add_comm, smul_add]

theorem oddW_smul (a : WallTen) (r : K) : oddW (r • a) = r • oddW a := by
  funext θ x
  simp only [Pi.smul_apply, oddW]
  rw [← smul_sub, smul_comm _ r]

theorem dmom_linear (σ : Speed) (g : LabTen) :
    LinearHere (fun h => SmoothT h (shell 1 1)) (Lab.dmom σ g) where
  contains_zero := .zero
  contains_neg hh := hh.neg
  add hh hj := by
    unfold dmom
    rw [← oddW_add, (coef_linear 3).add hh hj, inert_add, dDrive_add]
    refine congrArg oddW ?_
    funext θ x
    simp only [Pi.add_apply, dDensity_add, ADS.atf_add]
  smul hh c := by
    unfold dmom
    rw [← oddW_smul, (coef_linear 3).smul hh, inert_smul, dDrive_smul]
    refine congrArg oddW ?_
    funext θ x
    simp only [Pi.smul_apply, dDensity_smul, ADS.atf_smul]

end

/-! ## Bulk and screen -/

section

open Filter Cal

variable [Zoom] [Cal.ZoomTheory] [Collar.Theory]
variable {x : KV 4} {g : FG.Disk K K}

theorem stripM_smul (hg : niceM g x) (n : ℕ) (c : K) :
    FG.stripM n (c • g) x = c • FG.stripM n g x := by
  ext i j
  let f y := g y i j
  change FG.strip n (fun y => c * f y) x = c * FG.strip n f x
  have hf : nice f x := hg i j
  by_cases h : Collar.z x = 0
  · rw [FG.strip_of_zero h, FG.strip_of_zero h]
    rw [← Collar.put_tail x] at hf
    exact coeff_const_mul c (FG.nice_ray hf) n
  · rw [FG.strip_of_ne h, FG.strip_of_ne h]
    exact mul_left_comm _ _ _

theorem stripM_congr {j : FG.Disk K K} (n : ℕ) (e : g =ᶠ[hood x] j) :
    FG.stripM n g x = FG.stripM n j x :=
  ((Slide.same.mpr e).stripM rfl n).eq

theorem niceVolume (hg : niceM g x) (hd : (g x).det ≠ 0) :
    nice (EE.Spot.vol g) x :=
  nice_rt hg.det hd

theorem dres_here (hg : niceM g x) (hd : (g x).det ≠ 0) :
    LinearHere (fun h => niceM h x) (fun h => FG.dres (EE.Spot.vol g) g h x) := by
  let D := WAction.dS Collar.z (EE.Spot.vol g) g
  have niceD {h} (hh : niceM h x) : niceM (D h) x :=
    WAction.nice_dT .den (Collar.nice_z _) (niceVolume hg hd) hg hd hh
  have slot (y) : WAction.Slot y (fun h => D h y) :=
    WAction.dT_slot .den _ _ _ _
  refine ⟨niceM.const _, fun h => h.neg, ?_, ?_⟩
  · intro h j hh hj
    have e : D (h+j) =ᶠ[hood x] D h + D j := by
      filter_upwards [hh.eventually, hj.eventually] with y a b
      exact (slot y).add a b
    exact (stripM_congr 4 e).trans (FG.stripM_add (niceD hh) (niceD hj) _)
  · intro h hh c
    have e : D (c • h) =ᶠ[hood x] c • D h := by
      filter_upwards [hh.eventually] with y a
      exact (slot y).smul c a
    exact (stripM_congr 4 e).trans (stripM_smul (niceD hh) _ c)

theorem div_here (g : FG.Disk K K) (x : KV 4) :
    LinearHere (fun h => niceM h x) (fun h => WAction.divB kZ g h x) where
  contains_zero := niceM.const _
  contains_neg h := h.neg
  add {h j} hh hj := by
    unfold WAction.divB
    have e : EE.Spot.divDen g (h+j) x = _ :=
      (EE.Spot.divDen_linear g).add hh hj
    rw [Pi.add_apply, e, EE.pair_add, add_smul, smul_add, add_add_add_comm]
  smul {h} hh c := by
    unfold WAction.divB
    have e : EE.Spot.divDen g (c • h) x = _ :=
      (EE.Spot.divDen_linear g).smul c hh
    rw [Pi.smul_apply, e, EE.pair_smul, mul_smul, smul_comm _ c, ← smul_add]

open WAction.Skin

variable (μ : KV 4 → K) (g : FG.Disk K K) (ξ : KV 4 → KV 4)
variable {h j : FG.Disk K K}

theorem dSecond_add (hh : niceM h x) (hj : niceM j x) :
    dSecond g ξ (h+j) x = dSecond g ξ h x + dSecond g ξ j x := by
  have e : EE.Spot.linChrist g (h+j) x = _ :=
    (EE.Spot.linChrist_linear g).add hh hj
  ext i j'
  simp only [dSecond, e, Pi.add_apply, Matrix.add_apply, Matrix.of_apply, add_mul,
    Finset.sum_add_distrib, neg_add]

theorem dSecond_smul (hh : niceM h x) (c : K) :
    dSecond g ξ (c • h) x = c • dSecond g ξ h x := by
  have e : EE.Spot.linChrist g (c • h) x = _ :=
    (EE.Spot.linChrist_linear g).smul c hh
  ext i j'
  simp only [dSecond, e, Pi.smul_apply, Matrix.smul_apply, Matrix.of_apply,
    smul_eq_mul, mul_assoc, ← Finset.mul_sum, mul_neg]

theorem dTangent_add :
    dTangent g ξ (h+j) x = dTangent g ξ h x + dTangent g ξ j x :=
  (EE.linInv_linear ..).map_add (h x) (j x)

theorem dTangent_smul (c : K) :
    dTangent g ξ (c • h) x = c • dTangent g ξ h x :=
  (EE.linInv_linear ..).map_smul c (h x)

theorem dMeanNum_add (hh : niceM h x) (hj : niceM j x) :
    dMeanNum g ξ (h+j) x = dMeanNum g ξ h x + dMeanNum g ξ j x := by
  unfold dMeanNum
  rw [dSecond_add g ξ hh hj, dTangent_add, EE.add_pair, EE.pair_add, add_add_add_comm]

theorem dMeanNum_smul (hh : niceM h x) (c : K) :
    dMeanNum g ξ (c • h) x = c * dMeanNum g ξ h x := by
  unfold dMeanNum
  rw [dSecond_smul g ξ hh, dTangent_smul, EE.smul_pair, EE.pair_smul, mul_add]

theorem momVol_add :
    WAction.Skin.mom (dVol μ g (h+j)) g ξ x =
      WAction.Skin.mom (dVol μ g h) g ξ x + WAction.Skin.mom (dVol μ g j) g ξ x := by
  dsimp only [WAction.Skin.mom, dVol]
  rw [Pi.add_apply, (EE.linVol_linear ..).map_add, mul_add, add_smul]

theorem momVol_smul (c : K) :
    WAction.Skin.mom (dVol μ g (c • h)) g ξ x =
      c • WAction.Skin.mom (dVol μ g h) g ξ x := by
  dsimp only [WAction.Skin.mom, dVol]
  rw [Pi.smul_apply, (EE.linVol_linear ..).map_smul, smul_eq_mul, mul_left_comm _ c,
    mul_smul]

theorem dMom_add (hh : niceM h x) (hj : niceM j x) :
    dMom μ g ξ (h+j) x = dMom μ g ξ h x + dMom μ g ξ j x := by
  dsimp only [dMom]
  rw [momVol_add, dMeanNum_add g ξ hh hj, dSecond_add g ξ hh hj, dTangent_add]
  simp only [mul_add, add_mul, add_smul, smul_add, smul_sub]
  abel

theorem dMom_smul (hh : niceM h x) (c : K) :
    dMom μ g ξ (c • h) x = c • dMom μ g ξ h x := by
  dsimp only [dMom]
  rw [momVol_smul, dMeanNum_smul g ξ hh, dSecond_smul g ξ hh, dTangent_smul, mul_smul c]
  simp only [mul_smul_comm, smul_mul_assoc, smul_comm _ c, ← smul_add, ← smul_sub]

theorem dMom_phys_here (hx : kZ x ≠ 0) :
    LinearHere (fun h => niceM h x)
      (fun h => dMom μ g ξ (WAction.phys kZ h) x) := by
  have niceP {h : FG.Disk K K} (hh : niceM h x) : niceM (WAction.phys kZ h) x :=
    WAction.nice_phys (Collar.nice_z _) hx hh
  refine ⟨niceM.const _, fun h => h.neg, ?_, ?_⟩
  · intro h j hh hj
    have e : WAction.phys kZ (h+j) = WAction.phys kZ h + WAction.phys kZ j :=
      funext fun y => smul_add _ (h y) (j y)
    rw [e]
    exact dMom_add _ _ _ (niceP hh) (niceP hj)
  · intro h hh c
    have e : WAction.phys kZ (c • h) = c • WAction.phys kZ h :=
      funext fun y => smul_comm _ c (h y)
    rw [e]
    exact dMom_smul _ _ _ (niceP hh) c

end

variable [Request] [Design] [Block] [Loom]
variable [GenericTheory] [TorusTheory] [Cal.ZoomTheory] [Collar.Theory]

theorem stamp_linear {U : Set (KV 4)} {x : KV 4} (ν θ : Phase) (hx : x ∈ U)
    {A : Type} [AddCommGroup A] [Module K A] {P : FG.Disk K K → A}
    (hp : LinearHere (fun h => Cal.niceM h x) P) :
    LinearHere (fun h => SmoothT h U) (fun h => P (stamp ν h θ)) where
  contains_zero := .zero
  contains_neg hh := hh.neg
  add hh hj := hp.add (hh.nice_stamp ν θ hx) (hj.nice_stamp ν θ hx)
  smul hh c := hp.smul (hh.nice_stamp ν θ hx) c

theorem divB_linear (ν : Phase) (g : LabTen) (θ : Phase) {U x} (hx : x ∈ U) :
    LinearHere (fun h => SmoothT h U) (fun h => divB ν g h θ x) :=
  stamp_linear ν (θ - x 0 • ν) hx (div_here (stamp ν g (θ - x 0 • ν)) x)

theorem linMomIn_linear (ν : Phase) (g : LabTen) (θ : Phase) {U x} (hx : x ∈ U)
    (hz : kZ x ≠ 0) :
    LinearHere (fun h => SmoothT h U) (fun h => linMomIn ν g h θ x) :=
  let G := stamp ν (phys g) (θ - x 0 • ν)
  stamp_linear ν _ hx (dMom_phys_here (EE.Spot.vol G) G conormal hz)

theorem linRes_linear {σ : Speed} {R g} (hg : FitG σ R g)
    (θ : Phase) {x} (hx : x ∈ shell R 1) :
    LinearHere (fun h => SmoothT h (shell R 1)) (fun h => linRes σ.ν g h θ x) :=
  let φ := θ - x 0 • σ.ν
  stamp_linear σ.ν φ hx
    (dres_here (hg.toSmoothT.nice_stamp σ.ν φ hx) (hg.det _ x hx))

end Brush

variable [Request] [Design] [Block] [Loom]
variable [GenericTheory] [TorusTheory] [Cal.ZoomTheory] [Collar.Theory]
variable (ν : Phase) (g : LabTen) (θ : Phase) {U : Set (KV 4)} {x : KV 4} (hx : x ∈ U)
include hx

theorem dN_linear :
    LinearHere (fun h => SmoothT h U) (fun h => dN ν g h θ x) :=
  let G := stamp ν g (θ - x 0 • ν)
  let slot := WAction.dT_slot .ric kZ (EE.Spot.vol G) G x
  Brush.stamp_linear ν (θ - x 0 • ν) hx
    (P := fun h => WAction.dN kZ G h x)
    ⟨Cal.niceM.const _, fun h => h.neg, slot.add, fun h c => slot.smul c h⟩

theorem dB_linear :
    LinearHere (fun h => SmoothT h U) (fun h => dB ν g h θ x) :=
  let G := stamp ν g (θ - x 0 • ν)
  let slot := WAction.dT_slot .ein kZ (EE.Spot.vol G) G x
  Brush.stamp_linear ν (θ - x 0 • ν) hx
    (P := fun h => WAction.dB kZ G h x)
    ⟨Cal.niceM.const _, fun h => h.neg, slot.add, fun h c => slot.smul c h⟩

theorem dS_linear :
    LinearHere (fun h => SmoothT h U) (fun h => dS ν g h θ x) :=
  let G := stamp ν g (θ - x 0 • ν)
  let slot := WAction.dT_slot .den kZ (EE.Spot.vol G) G x
  Brush.stamp_linear ν (θ - x 0 • ν) hx
    (P := fun h => WAction.dS kZ (EE.Spot.vol G) G h x)
    ⟨Cal.niceM.const _, fun h => h.neg, slot.add, fun h c => slot.smul c h⟩

end

namespace Brush

set_option linter.unusedSectionVars false

open ZoomCalc Ext
open scoped Matrix ZFast

/-! ## Changes of frame -/

section

variable [Zoom] {n : ℕ} (A B g : KMat n n)

/-- Matrix action encountered in changes of coframe. -/
@[expose] noncomputable def setFrame : KMat n n := Aᵀ * g * A

theorem setFrame_setFrame :
    setFrame A (setFrame B g) = setFrame (B*A) g := by
  simp only [setFrame, Matrix.transpose_mul, mul_assoc]

theorem setFrame_one : setFrame 1 g = g := by
  rw [setFrame, Matrix.transpose_one, one_mul, mul_one]

theorem setFrame_zero : setFrame A 0 = 0 := by rw [setFrame, mul_zero, zero_mul]

theorem setFrame_smul (c : K) : setFrame A (c • g) = c • setFrame A g := by
  rw [setFrame, setFrame, mul_smul_comm, smul_mul_assoc]

theorem setFrame_symm (hg : g.IsSymm) : (setFrame A g).IsSymm := by
  rw [Matrix.IsSymm, setFrame, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_transpose, hg.eq, mul_assoc]

variable {A}

theorem setFrame_cancel (h : IsUnit A.det) : setFrame A⁻¹ (setFrame A g) = g := by
  rw [setFrame_setFrame, Matrix.mul_nonsing_inv _ h, setFrame_one]

theorem setFrame_cancel' (h : IsUnit A.det) : setFrame A (setFrame A⁻¹ g) = g := by
  rw [setFrame_setFrame, Matrix.nonsing_inv_mul _ h, setFrame_one]

theorem setFrame_annihilates (h : IsUnit A.det) {v : KV n} (hv : A *ᵥ v = v) :
    setFrame A g *ᵥ v = 0 ↔ g *ᵥ v = 0 := by
  have h' : IsUnit (Aᵀ) := by rwa [Matrix.isUnit_iff_isUnit_det, Matrix.det_transpose]
  rw [setFrame, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hv]
  exact (Matrix.mulVec_injective_of_isUnit h').eq_iff' (Matrix.mulVec_zero _)

open Cal
variable [Cal.ZoomTheory] {f : K → KMat n n}

theorem setFrame_coeff (hf : niceAtM f 0) (m : ℕ) :
    coeffM m (fun t => setFrame B (f t)) 0 = setFrame B (coeffM m f 0) := by
  have hg := (niceAtM.const Bᵀ).mul hf
  unfold setFrame
  ext i j
  rw [coeffM_apply, Matrix.mul_apply]
  refine (coeff_sum (fun l => (hg i l).mul (niceAt.const (B l j))) m (s := Finset.univ)).trans ?_
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [coeff_mul_const (hg i l)]
  apply congrArg (· * _)
  simp_rw [Matrix.mul_apply]
  rw [coeff_sum (fun a => (niceAt.const (Bᵀ i a)).mul (hf a l))]
  exact Finset.sum_congr rfl fun a _ => coeff_const_mul (Bᵀ i a) (hf a l) m

end

section

variable [Zoom]
open Collar

theorem mirror_t : mirDiskᵀ = mirDisk := Matrix.diagonal_transpose _

theorem mirror_sq : mirDisk * mirDisk = 1 := by
  simp [mirDisk, Matrix.diagonal_mul_diagonal]
  funext i
  cases i using Fin.cases <;> simp

theorem mirror_setFrame (A : KMat 4 4) :
    mirDisk * A * mirDisk = setFrame mirDisk A := by rw [setFrame, mirror_t]

theorem mirror_border : mirDisk = border (-1) := by
  ext i j
  cases i using Fin.cases <;> cases j using Fin.cases <;>
    simp [mirDisk, Matrix.diagonal_apply, border, block_succ, put_succ,
      eq_comm (a := (0 : Fin 4)), Matrix.one_apply]
  split <;> simp

theorem mirror_g (t : K) (x : KV 3) :
    g (put t (-x)) = mirDisk * g (put t x) * mirDisk := by
  have h : mirDisk * g (put t x) = g (put t x) * mirDisk := by
    simp only [mirDisk, g, Matrix.diagonal_mul_diagonal, mul_comm]
  rw [h, mul_assoc, mirror_sq, mul_one]
  simp [g, factor]

theorem mirror_tilt (d : K) (ω x : KV 3) :
    mirDisk * tilt d ω (-x) = tilt d ω x * mirDisk := by
  have h : spin ω (-x) = -spin ω x := by
    funext i
    simp only [spin, Pi.neg_apply, mul_neg, neg_sub_neg]
    split <;> [rw [neg_sub]; split <;> rw [neg_sub]]
  simp [mirror_border, border, tilt, block_mul, h, Matrix.neg_mulVec]

theorem mirror_frame (y : K) (w : KV 3) :
    mirDisk * frame y (-w) = frame y w * mirDisk := by
  simp [mirror_border, border, frame, block_mul, proj, nn, Matrix.neg_mulVec, Matrix.vecMul_neg,
    smul_sub]
theorem readPack (g : FG.Disk K K) (y t : K) (w : KV 3) :
    FG.pack g y t w = Collar.co y ^ 2 • setFrame (frame y w) (g (pt y t w)) := rfl

theorem readFrame (A : KMat 3 3) (B : KMat 4 4) :
    FG.tg (setFrame (border A) B) = setFrame A (FG.tg B) := by
  rw [setFrame, border_transpose, FG.tg_right, FG.tg_left]; rfl

theorem mirror_gamma (g : FG.Disk K K) (y t : K) (w : KV 3)
    (e : g (pt y t (-w)) = mirDisk * g (pt y t w) * mirDisk) :
    FG.gamma g y t (-w) = FG.gamma g y t w := by
  rw [FG.gamma_tg, FG.gamma_tg, readPack, e, mirror_setFrame, setFrame_setFrame, mirror_frame,
    ← setFrame_setFrame, ← setFrame_smul, ← readPack, mirror_border, readFrame]
  simp [setFrame]

variable [Cal.ZoomTheory] [Collar.Theory]
open Filter

theorem eventually_ray {R : K} (h : R < 1) :
    ∀ᶠ y in Cal.hoodAt (0 : K), 0 < y → ∀ t (w : KS2),
      pt y t w.1 ∈ shell R 1 := by
  have lo := ((FG.nice_rad FG.zero_abs).sub (Cal.niceAt.const R)).eventually_pos
    (by simpa [Collar.rad] using sub_pos.mpr h)
  filter_upwards [lo, FG.abs_eventually FG.zero_abs] with y h₀ hy
  intro hp t w
  change krad (tail (pt y t w.1)) ∈ Set.Icc R 1
  rw [pt, tail_put, krad_smul, KSph.krad_val, mul_one, abs_of_pos (rad_pos hy)]
  exact ⟨(sub_pos.mp h₀).le, (div_le_one (by positivity)).mpr (by linarith only [hp])⟩

theorem nice_gamma {g : FG.Disk K K} {t : K} {w : KV 3} (hg : Cal.niceM g (put t w)) :
    Cal.niceAtM (fun y => FG.gamma g y t w) 0 :=
  fun i j => FG.nice_pack_zero hg i.succ j.succ

end

section

variable [Zoom] [GenericTheory]

theorem compact_annulus (R r : K) :
    CompactZ {x : KV 3 | krad x ∈ Set.Icc R r} := by
  let f : K × KS2 → KV 3 := fun p => p.1 • p.2.1
  have hf : SmoothZ f Set.univ :=
    SmoothZ.id'.fst.smul SmoothZ.id'.snd.ksph_val
  have e : f '' (Set.Icc (max 0 R) r ×ˢ Set.univ) = {x | krad x ∈ Set.Icc R r} := by
    ext x
    constructor
    · rintro ⟨⟨u,v⟩,⟨⟨l,h⟩,_⟩,rfl⟩
      change krad (u • v.1) ∈ Set.Icc R r
      rw [krad_smul, KSph.krad_val, mul_one, abs_of_nonneg (max_le_iff.mp l).1]
      exact ⟨(max_le_iff.mp l).2,h⟩
    · rintro ⟨l,h⟩
      exact ⟨⟨krad x, KSph.toSph x⟩, ⟨⟨max_le (krad_nonneg x) l, h⟩, trivial⟩,
        KSph.krad_smul_toSph x⟩
  rw [← e]
  exact ((KModel.compactZ_Icc ..).prod (compactZ_ksph 2)).image
    (hf.liftsOn.mono (Set.subset_univ _))

end

variable [Request] [Design] [Block] [Loom]
variable [GenericTheory] [TorusTheory] [Cal.ZoomTheory] [Collar.Theory]

theorem coef_invt {R : K} {g : LabTen} (_ : 0 ≤ R) (u : R < 1)
    (hg : SmoothT g (shell R 1)) (e : InvtT g (shell R 1)) (n : ℕ) :
    InvtW (coef n g) := by
  intro θ t v
  have h (w : KS2) := nice_gamma (hg.nice θ (shell_wall u.le t w))
  apply Cal.coeffM_of_pos (h (-v)) (h v)
  filter_upwards [eventually_ray u] with y hy
  intro p
  apply mirror_gamma
  rw [Collar.pt, smul_neg]
  exact e θ t _ (hy p t v)

/-- Fields constant in phase and time. -/
theorem smooth_static {R r : K} {f : KV 3 → KMat 4 4} (hf : PatchZ f Set.univ) :
    SmoothT (fun _ x => f (space x)) (shell R r) where
  phase _ _ _ _ _ := rfl
  time _ _ _ _ _ _ := rfl
  smooth := by
    have h := (hf.mono (Set.subset_univ _)).smoothZ (compact_annulus R r)
    obtain ⟨p,hp⟩ := h
    have proj : RegularZ p (fun z : Phase × KV 4 => space z.2) (Set.univ ×ˢ shell R r) :=
      .pi fun i => RegularZ.id'.snd.apply i.succ
    refine (hp.comp proj (fun _ hx => hx.2) ?_).smoothZ
    intro x _ y hy
    obtain ⟨q,m,c⟩ := hy
    exact ⟨q,m,fun i => c.2 i.succ⟩

theorem smooth_setFrame {R r : K} {a g : LabTen}
    (ha : SmoothT a (shell R r)) (hg : SmoothT g (shell R r)) :
    SmoothT (fun θ x => setFrame (a θ x) (g θ x)) (shell R r) where
  phase x hx θ j h := congrArg₂ _ (ha.phase x hx θ j h) (hg.phase x hx θ j h)
  time θ t x hx j h := congrArg₂ _ (ha.time θ t x hx j h) (hg.time θ t x hx j h)
  smooth :=
    let e : SmoothZ (fun p => (a p.1 p.2)ᵀ) (Set.univ ×ˢ shell R r) :=
      .matrix fun _ _ => ha.smooth.entry _ _
    (e.mul hg.smooth).mul ha.smooth

/-! ## Change between inertial and lab frames -/

variable [ArcTheory]
variable {σ : Speed} (p : 0 < 1 + σ.d0)

theorem speed_zero_pos : 0 < (1 : K) + (0 : Speed).d0 := by
  change (0 : K) < 1 + 0
  rw [add_zero]; exact one_pos

theorem wCo_zero (v : KS2) : wCo 0 v = 1 := by
  have e : Collar.spin 0 v.1 = 0 := by funext i; simp [Collar.spin]
  change Collar.wtilt 0 0 v.1 = 1
  simp [Collar.wtilt, e]

theorem inert_zero (a : WallTen) : inert 0 a = a := by
  funext θ p; simp [inert, wCo_zero]

theorem smooth_pull (σ : Speed) {R r : K} {h : LabTen} (hh : SmoothT h (shell R r)) :
    SmoothT (pullT σ h) (shell R r) := by
  have e : PatchZ (Collar.tilt σ.d0 σ.Ω) Set.univ := by zpatch
  exact smooth_setFrame (smooth_static e) hh

theorem pull_gamma (σ : Speed) (h : LabTen) (θ : Phase) (y t : K) (v : KS2) :
    FG.gamma (pullT σ h θ) y t v.1 =
      setFrame (wCo σ v) (FG.gamma (h θ) y t v.1) := by
  have f : co σ (Collar.pt y t v.1) * Collar.frame y v.1 =
      Collar.frame y v.1 * Collar.border (wCo σ v) := by
    change Collar.tilt σ.d0 σ.Ω (Collar.tail _) * _ = _
    rw [Collar.pt, Collar.tail_put]
    exact Collar.tilt_frame v.property _ _ _
  have e (x) : pullT σ h θ x = setFrame (co σ x) (h θ x) := rfl
  rw [FG.gamma_tg, FG.gamma_tg, readPack, e, setFrame_setFrame, f, ← setFrame_setFrame,
    ← setFrame_smul, readFrame, readPack]

include p

theorem unit_co (x : KV 4) : IsUnit (co σ x).det := by
  rw [co, Collar.det_tilt]; exact isUnit_iff_ne_zero.mpr p.ne'

theorem unit_wCo (v : KS2) : IsUnit (wCo σ v).det := by
  rw [wCo, Collar.det_wtilt _ _ v.property]
  exact isUnit_iff_ne_zero.mpr p.ne'

theorem smooth_push {R r : K} {h : LabTen} (hh : SmoothT h (shell R r)) :
    SmoothT (pushT σ h) (shell R r) := by
  have e : PatchZ (fun x => (Collar.tilt σ.d0 σ.Ω x)⁻¹) Set.univ := by
    zpatch
    intro x _
    rw [Collar.det_tilt]; exact p.ne'
  exact smooth_setFrame (smooth_static e) hh

theorem push_pull (h : LabTen) : pushT σ (pullT σ h) = h :=
  funext fun θ => funext fun x => setFrame_cancel (h θ x) (unit_co p x)

theorem pull_push (h : LabTen) : pullT σ (pushT σ h) = h :=
  funext fun θ => funext fun x => setFrame_cancel' (h θ x) (unit_co p x)

theorem pull_dDrive (h : LabTen) : dDrive σ (pullT σ h) = dDrive 0 h := by
  unfold dDrive
  rw [inert_zero]
  funext θ q
  dsimp only [inert, coef, FG.coef]
  rw [Cal.coeffM_zero, Cal.coeffM_zero, pull_gamma]
  exact setFrame_cancel _ (unit_wCo p q.2)

theorem pull_coef (n : ℕ) {h : LabTen} (hh : SmoothT h (shell 1 1)) :
    inert σ (coef n (pullT σ h)) = coef n h := by
  funext θ q
  have hq := shell_wall le_rfl q.1 q.2
  dsimp only [inert, coef, FG.coef]
  simp_rw [pull_gamma]
  rw [setFrame_coeff _ (nice_gamma (hh.nice θ hq))]
  exact setFrame_cancel _ (unit_wCo p q.2)

theorem inert_zero_iff (a : WallTen) : inert σ a = 0 ↔ a = 0 := by
  constructor
  · intro h
    funext θ q
    have e : setFrame (wCo σ q.2)⁻¹ (a θ q) = 0 := congrFun (congrFun h θ) q
    rw [← setFrame_cancel' (a θ q) (unit_wCo p q.2), e, setFrame_zero]; rfl
  · rintro rfl; funext θ q; exact setFrame_zero _

theorem pull_radial (h : LabTen) (u : K) :
    radialVar (pullT σ h) u ↔ radialVar h u := by
  unfold radialVar
  refine forall_congr' fun θ => forall_congr' fun x => forall_congr' fun _ => ?_
  have e : co σ x *ᵥ Collar.put 0 (Collar.tail x) = Collar.put 0 (Collar.tail x) := by
    simp [co, Collar.tilt, Collar.block_mulVec]
  exact setFrame_annihilates (h θ x) (unit_co p x) e

theorem pull_invt {U} (h : LabTen) : InvtT (pullT σ h) U ↔ InvtT h U := by
  unfold InvtT
  refine forall_congr' fun θ => forall_congr' fun t => forall_congr' fun x =>
    forall_congr' fun _ => ?_
  have e (y) : pullT σ h θ y = setFrame (co σ y) (h θ y) := rfl
  have f : mirDisk * co σ (ktx t (-x)) = co σ (ktx t x) * mirDisk := by
    simp only [co]
    change mirDisk * Collar.tilt σ.d0 σ.Ω (Collar.tail (Collar.put t (-x))) =
      Collar.tilt σ.d0 σ.Ω (Collar.tail (Collar.put t x)) * _
    rw [Collar.tail_put, Collar.tail_put, mirror_tilt]
  rw [e, e, mirror_setFrame, setFrame_setFrame, ← f, ← setFrame_setFrame, mirror_setFrame]
  exact (Function.LeftInverse.injective (fun g => setFrame_cancel g (unit_co p _))).eq_iff

theorem pull_var {R h} (hh : FitH 0 R h) : FitH σ R (pullT σ h) where
  toSmoothT := smooth_pull σ hh.toSmoothT
  radii := hh.radii
  pos := p
  symm θ x hx := setFrame_symm _ _ (hh.symm θ x hx)
  deck θ t x hx := congrArg (setFrame (co σ _)) (hh.deck θ t x hx)
  invt := (pull_invt p h).mpr hh.invt
  radial := let ⟨_,hu,e⟩ := hh.radial; ⟨_,hu,(pull_radial p ..).mpr e⟩
  coef1 := (inert_zero_iff p _).mp ((pull_coef p _ hh.wall_smooth).trans hh.coef1)
  atf := by rw [pull_dDrive p]; exact hh.atf
  odd := by rw [pull_dDrive p]; exact hh.odd

omit p in
theorem push_var {R h} (hh : FitH σ R h) : FitH 0 R (pushT σ h) where
  toSmoothT := smooth_push hh.pos hh.toSmoothT
  radii := hh.radii
  pos := speed_zero_pos
  symm θ x hx := setFrame_symm _ _ (hh.symm θ x hx)
  deck θ t x hx := congrArg (setFrame (co σ _)⁻¹) (hh.deck θ t x hx)
  invt := by rw [← pull_invt hh.pos, pull_push hh.pos]; exact hh.invt
  radial := by
    obtain ⟨u,hu,e⟩ := hh.radial
    refine ⟨u,hu,(pull_radial hh.pos ..).mp ?_⟩
    rwa [pull_push hh.pos]
  coef1 := by
    rw [← pull_coef hh.pos _ (smooth_push hh.pos hh.wall_smooth), pull_push hh.pos,
      inert_zero_iff hh.pos, hh.coef1]
  atf := by rw [← pull_dDrive hh.pos, pull_push hh.pos]; exact hh.atf
  odd := by rw [← pull_dDrive hh.pos, pull_push hh.pos]; exact hh.odd

/-! ## Radial gauge and the screen -/

omit p
open Collar (put tail)

theorem conormal_dir (x : KV 4) :
    conormal x = (-(krad (tail x))⁻¹) • put 0 (tail x) := by
  change put 0 (-(krad (tail x))⁻¹ • tail x) = _
  funext i
  cases i using Fin.cases
  · rw [Collar.put_zero, Pi.smul_apply, Collar.put_zero, smul_zero]
  · rw [Collar.put_succ, Pi.smul_apply, Pi.smul_apply, Collar.put_succ]

theorem conormal_sq {x : KV 4} (hx : krad (space x) ≠ 0) :
    conormal x ⬝ᵥ conormal x = 1 := by
  rw [conormal_dir, smul_dotProduct, dotProduct_smul, Collar.dot_put, zero_mul, zero_add,
    ← krad_sq, smul_eq_mul, smul_eq_mul, ← mul_assoc, ← pow_two, neg_sq, inv_pow]
  exact inv_mul_cancel₀ (pow_ne_zero _ hx)

theorem g_conormal (x : KV 4) :
    Collar.g x *ᵥ conormal x = Collar.factor (tail x) ^ 2 • conormal x := by
  rw [conormal_dir, Matrix.mulVec_smul, smul_comm (Collar.factor _ ^ 2)]
  apply congrArg (_ • ·)
  funext i
  simp only [Collar.g, Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul]
  split
  · subst i; rw [Collar.put_zero, mul_zero, mul_zero]
  · rfl

theorem radial_conormal_pos {g : FG.Disk K K} {x : KV 4} (hg : FG.Radial g x)
    (hd : (g x).det ≠ 0) (hx : krad (space x) ≠ 0) :
    0 < conormal x ⬝ᵥ ((g x)⁻¹ *ᵥ conormal x) := by
  have he : (g x - Collar.g x) *ᵥ conormal x = 0 := by
    have h : (g x - Collar.g x) *ᵥ put 0 (tail x) = 0 := hg
    rw [conormal_dir, Matrix.mulVec_smul, h, smul_zero]
  rw [Matrix.sub_mulVec, g_conormal, sub_eq_zero] at he
  apply pos_of_mul_pos_right _ (pow_pos (FG.pos_factor (tail x)) 2).le
  rw [← smul_eq_mul, ← dotProduct_smul, ← Matrix.mulVec_smul, ← he, Matrix.mulVec_mulVec,
    Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hd), Matrix.one_mulVec,
    conormal_sq hx]
  exact one_pos

/-! ## Tilted vacuum -/

variable [FG.Theory] [Collar.ShiftAPI] [Cal.Circle K] [Cal.CircleLaw K]

theorem bgT_zero (θ : Phase) : bgT 0 θ = Collar.g :=
  Collar.shift_zero

theorem pull_bg (σ : Speed) : pullT σ (bgT 0) = bgT σ := by
  funext θ x
  rw [pullT, bgT_zero]
  rfl

theorem bg_radial (σ : Speed) {u : K} (_ : 0 < u) : radial (bgT σ) u :=
  fun _ _ _ => Collar.radial_shift ..

include p

theorem bg_clean : Clean σ.ν (bgT σ) := by
  intro θ t v
  let g := Collar.shift σ.d0 σ.Ω
  change FG.Clean g t v.1
  have h (x) : EE.Spot.IsMetricAt g x := Collar.metric_shift p.ne' _ x
  have hr : FG.Here t v.1 (FG.Radial3 g) :=
    FG.Here.of_forall fun _ _ hw => FG.radial3_side hw (h _).nice
      (.of_forall fun _ => Collar.radial_shift ..)
  apply FG.Here.self _ v.property
  apply (FG.order_N v.property (.of_metric (h _)) hr).mp
  have e : WAction.N Collar.z g = 0 := funext fun _ => Collar.N_shift p.ne' _ _
  rw [e]
  exact fun _ _ => FG.Order.zero ..

theorem bg_drive : drive σ (bgT σ) = 0 := by
  funext θ q
  dsimp only [drive, dDrive, inert, coef, FG.coef, bgT, Pi.zero_apply]
  rw [Cal.coeffM_zero, Collar.gamma_shift _ _ FG.zero_abs _ q.2.property, sub_eq_zero]
  exact setFrame_cancel _ (unit_wCo p _)

omit p in
theorem inert_bg_three (σ : Speed) :
    inert σ (coef 3 (bgT σ)) = 0 := by
  funext θ q
  dsimp only [inert, coef, bgT, Pi.zero_apply]
  rw [Collar.coef_three_shift _ _ _ q.2.property, mul_zero, zero_mul]

theorem bg_mom : mom σ (bgT σ) = 0 := by
  have e : dDrive σ (bgT σ) = fun _ q => Collar.tang 0 q.2.1 :=
    funext fun θ => funext fun q => sub_eq_zero.mp (congrFun (congrFun (bg_drive p) θ) q)
  unfold mom
  rw [inert_bg_three,e]
  funext θ q
  simp only [oddW, Pi.zero_apply, sub_self, smul_zero]

theorem pull_dmom {h} (hh : SmoothT h (shell 1 1)) :
    dmom σ (bgT σ) (pullT σ h) = dmom 0 (bgT 0) h := by
  have e := pull_dDrive p (bgT 0)
  rw [pull_bg] at e
  unfold dmom
  rw [inert_bg_three, inert_bg_three, e, pull_dDrive p, pull_coef p 3 hh, inert_zero]

theorem bg_res (θ : Phase) (x) (_ : x ∈ shell 0 1) :
    res σ.ν (bgT σ) θ x = 0 := by
  let g := Collar.shift σ.d0 σ.Ω
  let μ := EE.Spot.vol g
  have e : WAction.S Collar.z μ g = 0 := by
    funext y
    have m : EE.Spot.IsMetricAt g y := Collar.metric_shift p.ne' _ y
    have z : WAction.N Collar.z g y = 0 := Collar.N_shift p.ne' _ y
    change WAction.T .den Collar.z μ g y = 0
    rw [WAction.convert_T .den _ _ (Fintype.card_fin _) m.isMetric, z,
      WAction.Raw.convertOut_zero]
  change FG.stripM 4 (WAction.S Collar.z μ g) x = 0
  have z : Cal.niceM (0 : FG.Disk K K) x := .const _
  rw [e, ← zero_smul K (0 : FG.Disk K K), stripM_smul z, zero_smul]

theorem bg_fit {R : K} (l : 0 ≤ R) (u : R < 1) :
    FitG σ R (bgT σ) := by
  have m (θ : Phase) (x) : EE.Spot.IsMetricAt (bgT σ θ) x :=
    Collar.metric_shift p.ne' _ x
  obtain ⟨r,rr,r1⟩ := exists_between u
  refine {
    toSmoothT := ?_
    radii := ⟨l,u⟩
    pos := p
    symm := fun θ x _ => (m θ x).isMetric.isSymm
    det := fun θ x _ => (m θ x).det_ne
    timelike := fun h θ x hx =>
      radial_conormal_pos (g := bgT σ θ) (Collar.radial_shift ..)
        (m θ x).det_ne (h.trans_le hx.1).ne'
    deck := fun _ _ _ _ => rfl
    invt := ?_
    radial := ⟨r,⟨rr,r1⟩,bg_radial σ (l.trans_lt rr)⟩
    coef1 := funext fun θ => funext fun q => (bg_clean p θ q.1 q.2).one
    atf := by rw [bg_drive p]; exact SignalW.zero.atf
    odd := by rw [bg_drive p]; exact SignalW.zero.odd
  }
  · have h : PatchZ (fun v => Collar.shift σ.d0 σ.Ω (put 0 v)) Set.univ := by zpatch
    exact smooth_static h
  · rw [← pull_bg, pull_invt p]
    intro θ t x _
    rw [bgT_zero]
    exact mirror_g ..

omit p

/-! ## Axial operator -/

variable [KGeom] {h : WallTen}

theorem hol_sphere (hh : SmoothW h) (θ : Phase) (x : KCyl) :
    HolAt (fun v => h θ (x.1, KSph.toSph v)) x.2.1 := by
  have hv : PatchZ (fun v => h θ (x.1, KSph.toSph v)) {v | v ≠ 0} := by
    zpatch [hh.patchZ]
    exact fun _ e => e
  exact hv.holAt (FG.wall_ne x.2.property)

theorem wAxle_smul (hh : SmoothW h) (c : K) (b : KV 3) :
    wAxle b (c • h) = c • wAxle b h := by
  funext θ x
  simp only [wAxle, Pi.smul_apply]
  rw [(hol_sphere hh θ x).difZ_const_smul, mul_smul_comm, smul_mul_assoc,
    ← smul_add, ← smul_add]

theorem wAxle_smul_left (hh : SmoothW h) (c : K) (b : KV 3) :
    wAxle (c • b) h = c • wAxle b h := by
  have e : skewAxle (c • b) = c • skewAxle b := by
    ext i j
    rw [Matrix.smul_apply, skewAxle, Matrix.of_apply, smul_kcross3]
    rfl
  funext θ x
  simp only [wAxle, Pi.smul_apply]
  rw [e, smul_kcross3, (hol_sphere hh θ x).difZ_dir_smul, Matrix.transpose_smul,
    smul_mul_assoc, mul_smul_comm, ← smul_add, ← smul_add]

end Brush

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Lab
