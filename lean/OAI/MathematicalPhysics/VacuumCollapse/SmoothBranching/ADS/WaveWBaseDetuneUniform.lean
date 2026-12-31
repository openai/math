module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Lab.WBaseDetuneAlgebra
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ReflectCommonEmptyKmanBridge
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationProduct
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationDisc
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.CommonEmptyGeoZoomAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseZPrice
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcMore

/-!
# Lab calculus: slices and uniformity

## Slices: Integral slices for the lab equations

* Assemble the algebra and linearity facts `LinearTheory`.
* `Pack`: patch regularity for families of fields. We pass
  derivatives through fixed-radius integrals on these patches;
  `wedge` is for varying outer radius.
* `Current.stokes`, `Current.tangent`: stamped divergence on a volume
  or on a round screen. Time slots (including the stamping shift)
  integrate to zero by periodicity; spatial slots by divergence over
  ordinary annuli. For screen currents only germwise tangency required:
  the radial derivative of the normal flux then vanishes on the sphere.

## Uniform: Uniformity for lab fields

Periodicity on a thicker shell plus patch regularity there give actual
uniform-width smoothness: translate events from a compact cell at a
common width. We also propagate open conditions uniformly this way.

* `Layer`, `Anchor`: symmetric fields, metrics regular through a shell.
* `Lens`: wall data before projecting for signals.
* `Stroke`: a regular family with velocity given through the shell;
  `bend`, `roam`: affine, phase translation.
* `Reel`: pass from separate analyticity in a parameter and on the
  shell to joint holomorphy, by analytic continuation through the shell
  on common discs. Gives the stroke for `Pencil`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS

set_option autoImplicit false

-- Internal lemmas under common assembly hypotheses.

set_option linter.unusedSectionVars false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
open scoped ZPatch

/-! ## Part: Slices -/

section
namespace Wave.Lab.Weigh

open Filter ZoomCalc Ext
open scoped Matrix ZFast

class Environment : Prop where
  p0 : TorusTheory
  p1 : KBridgeTheory
  p2 : KmanTheory
  p3 : GenericTheory
  p4 : IntegrationTheory
  p5 : ArcTheory
  p6 : ElemTheory
  p7 : Cal.ZoomTheory
  p8 : FG.Theory
  p9 : Collar.Theory
  p10 : Collar.ShiftAPI
  p11 : Hyp.ZoomAPI
  p12 : KShellTheory

attribute [scoped instance] Environment.p0 Environment.p1 Environment.p2 Environment.p3
  Environment.p4 Environment.p5 Environment.p6 Environment.p7 Environment.p8 Environment.p9
  Environment.p10 Environment.p11 Environment.p12

theorem environment [TorusTheory] [KBridgeTheory] [KmanTheory] [GenericTheory]
    [IntegrationTheory] [ArcTheory] [ElemTheory] [Cal.ZoomTheory] [FG.Theory] [Collar.Theory]
    [Collar.ShiftAPI] [Hyp.ZoomAPI] [KShellTheory] :
    Environment := by constructor <;> infer_instance

end Wave.Lab.Weigh
end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Wave.Lab.Weigh.environment

section
namespace Wave.Lab.Weigh

open Filter ZoomCalc Ext
open scoped Matrix ZFast

variable [Environment]

section
variable [Request] [Design] [Block] [Loom]

/-! ## Wall cylinders -/

abbrev unitTime := boxZ (0 : K) (2*K.pi)

abbrev globe : MeasureZ (Phase × KCyl) :=
  Phase.haar.prod (unitTime.prod kArea2)

theorem globe_eq (f : WField K) :
    wholeW f = ∫ᶻ p, f p.1 p.2 ∂globe := by
  simp only [globe, integralZ_prod]
  rfl

theorem globe_mass : Price 0 globe.mass := by
  unfold globe unitTime
  rw [MeasureZ.prod_mass, MeasureZ.prod_mass, Phase.haar_mass, kArea2_mass,
    boxZ_mass_k]
  zprice []

theorem wholeW_zero :
    wholeW (fun _ _ => 0) =
      0 := by
  simp only [globe_eq, integralZ_zero]

theorem wholeW_add (f g : WField K) :
    wholeW (fun θ x => f θ x + g θ x) =
      wholeW f + wholeW g := by
  simp only [globe_eq, integralZ_add]

theorem wholeW_sub (f g : WField K) :
    wholeW (fun θ x => f θ x - g θ x) =
      wholeW f - wholeW g := by
  simp only [globe_eq, integralZ_sub]

theorem wholeW_scale (c : K) (f : WField K) :
    wholeW (fun θ x => c * f θ x) =
      c * wholeW f := by
  simp only [globe_eq, integralZ_const_mul]

section
variable {n : ℕ} (A B C : KMat n n) (c : K)

theorem pair_zero_l : EE.pair 0 A = 0 := by simp [EE.pair]
theorem pair_zero_r : EE.pair A 0 = 0 := by simp [EE.pair]

theorem pair_add_l : EE.pair (A+B) C = EE.pair A C + EE.pair B C := by
  simp [EE.pair, add_mul, Finset.sum_add_distrib]
theorem pair_add_r : EE.pair A (B+C) = EE.pair A B + EE.pair A C := by
  simp [EE.pair, mul_add, Finset.sum_add_distrib]

theorem pair_scale_l : EE.pair (c • A) B = c * EE.pair A B := by
  simp [EE.pair, mul_assoc, Finset.mul_sum]
theorem pair_scale_r : EE.pair A (c • B) = c * EE.pair A B := by
  rw [EE.pair_comm, pair_scale_l, EE.pair_comm]
end

theorem pairW_eq (h k : WallTen) :
    pairW h k = wholeW (fun θ x => EE.pair (h θ x) (k θ x)) := by
  simp only [pairW, EE.pair_eq_trace]

theorem pairW_flip (h k : WallTen) : pairW h k = pairW k h := by
  rw [pairW_eq, pairW_eq]
  exact congrArg _ (by funext _ _; exact EE.pair_comm ..)

theorem pairW_zero_l (h : WallTen) : pairW 0 h = 0 := by
  simp only [pairW_eq, Pi.zero_apply, pair_zero_l, wholeW_zero]

theorem pairW_add_l (h j k : WallTen) : pairW (h+j) k = pairW h k + pairW j k := by
  simp only [pairW_eq, Pi.add_apply, pair_add_l, wholeW_add]

theorem pairW_scale_l (h k : WallTen) (c : K) : pairW (c • h) k = c * pairW h k := by
  simp only [pairW_eq, Pi.smul_apply, pair_scale_l, wholeW_scale]

theorem pairW_linear (k : WallTen) : LinearHere SmoothW (pairW · k) where
  contains_zero := .zero
  contains_neg := SmoothW.neg
  add _ _ := pairW_add_l ..
  smul _ _ := pairW_scale_l ..

theorem pairW_bound {h k} {a b : ℝ} (h₀ : SmoothW h) (k₀ : SmoothW k)
    (p : ∀ θ x, Price a (h θ x)) (q : ∀ θ x, Price b (k θ x)) :
    Price (a+b) (pairW h k) := by
  rw [pairW_eq, globe_eq, ← zero_add (a+b)]
  refine price_integralZ_finite globe_mass ?_ (fun ⟨θ,x⟩ _ => ?_)
  · refine (PatchZ.lifts ?_).mono (Set.subset_univ _)
    zpatch [h₀.smooth.patchZ, k₀.smooth.patchZ] unfolding [EE.pair]
  · dsimp
    unfold EE.pair
    exact Price.sum fun _ _ => Price.sum fun _ _ => ((p θ x).entry ..).mul ((q θ x).entry ..)

/-! ## Radial slices -/

def pole (r : K) (x : KCyl) : KV 4 :=
  ktx x.1 (r • x.2.1)

variable {R r s u : K}

@[scoped zpatch_pre] theorem pole_patch : PatchZ (Function.uncurry pole) Set.univ := by
  zpatch unfolding [pole]

@[scoped simp] theorem sp_tx (t : K) (x : KV 3) : space (ktx t x) = x :=
  ksp_ktx ..

theorem pole_radius (l : 0 ≤ r) (x : KCyl) : krad (space (pole r x)) = r := by
  rw [pole, sp_tx, krad_smul, KSph.krad_val, mul_one, abs_of_nonneg l]

theorem pole_mem (l : 0 ≤ u) (ll : R ≤ u) (rr : u ≤ r) (x : KCyl) :
    pole u x ∈ shell R r := by
  change krad _ ∈ Set.Icc R r
  rw [pole_radius l]
  exact ⟨ll,rr⟩

theorem at_mem (l : 0 ≤ r) (x : KCyl) : pole r x ∈ shell r r :=
  pole_mem l le_rfl le_rfl _

theorem boxK (l : R ≤ r) : (boxZ R r).set = Set.Icc R r := by
  rw [boxZ_set_k, Set.uIcc_of_le l]

theorem skin_eq (r : K) (f : TField K) :
    skin r f = r^2 * wholeW (fun θ x => f θ (pole r x)) := rfl

theorem skin_at_zero (f : TField K) : skin 0 f = 0 := by simp [skin]

theorem skin_through (l : 0 ≤ r) {f g : TField K}
    (e : ∀ θ x, x ∈ shell r r → f θ x = g θ x) :
    skin r f = skin r g := by
  rw [skin_eq, skin_eq]
  exact congrArg (fun F => r^2 * wholeW F)
    (by funext θ x; exact e θ _ (at_mem l x))

theorem skin_zero (r : K) :
    skin r (fun _ _ => 0) =
      0 := by
  simp only [skin_eq, wholeW_zero, mul_zero]

theorem skin_add (r : K) (f g : TField K) :
    skin r (fun θ x => f θ x + g θ x) =
      skin r f + skin r g := by
  simp only [skin_eq, wholeW_add, mul_add]

theorem skin_sub (r : K) (f g : TField K) :
    skin r (fun θ x => f θ x - g θ x) =
      skin r f - skin r g := by
  simp only [skin_eq, wholeW_sub, mul_sub]

theorem skin_scale (r : K) (c : K) (f : TField K) :
    skin r (fun θ x => c * f θ x) =
      c * skin r f := by
  simp only [skin_eq, wholeW_scale]
  ring

theorem bulk_zero (R r : K) :
    bulk R r (fun _ _ => 0) =
      0 := by
  simp only [bulk, skin_zero, integralZ_zero]

theorem bulk_add (R r : K) (f g : TField K) :
    bulk R r (fun θ x => f θ x + g θ x) =
      bulk R r f + bulk R r g := by
  simp only [bulk, skin_add, integralZ_add]

theorem bulk_sub (R r : K) (f g : TField K) :
    bulk R r (fun θ x => f θ x - g θ x) =
      bulk R r f - bulk R r g := by
  simp only [bulk, skin_sub, integralZ_sub]

theorem bulk_scale (R r : K) (c : K) (f : TField K) :
    bulk R r (fun θ x => c * f θ x) =
      c * bulk R r f := by
  simp only [bulk, skin_scale, integralZ_const_mul]

theorem through_shell {x : KV 4} (h : x ∈ shell u u) (l : u ∈ Set.Icc R r) :
    x ∈ shell R r :=
  ⟨l.1.trans h.1, h.2.trans l.2⟩

theorem bulk_through (l : 0 ≤ R) (r₀ : R ≤ r) {f g : TField K}
    (e : ∀ θ x, x ∈ shell R r → f θ x = g θ x) :
    bulk R r f = bulk R r g := by
  refine integralZ_congr' fun u hu => ?_
  rw [boxK r₀] at hu
  exact skin_through (l.trans hu.1) (fun θ x hx => e θ x (through_shell hx hu))

theorem bulk_self (R : K) (f : TField K) : bulk R R f = 0 := by
  unfold bulk
  calc
    _ = ∫ᶻ _ in R..R, skin R f := by
      refine integralZ_congr' fun u hu => ?_
      rw [boxK le_rfl] at hu
      obtain rfl := le_antisymm hu.1 hu.2
      rfl
    _ = 0 := by rw [integralZ_const, boxZ_mass_k, sub_self, zero_smul]

abbrev plate (R r : K) : Set (Phase × KV 4) := Set.univ ×ˢ shell R r
abbrev readsPlate (R r : K) (f : TField K) : Prop :=
  LiftsOn (Function.uncurry f) (plate R r)

theorem linearSkin (r) : LinearHere (readsPlate r r) (skin r) where
  contains_zero := .const _
  contains_neg h := h.neg
  add _ _ := skin_add ..
  smul _ _ := skin_scale ..

theorem linearBulk (R r) : LinearHere (readsPlate R r) (bulk R r) where
  contains_zero := .const _
  contains_neg h := h.neg
  add _ _ := bulk_add ..
  smul _ _ := bulk_scale ..

variable {f : TField K}

theorem liftPole (l : 0 ≤ R) (hf : readsPlate R r f) :
    LiftsOn (fun p => f p.2.1 (pole p.1 p.2.2)) (Set.Icc R r ×ˢ globe.set) := by
  refine hf.comp (U := Set.Icc R r ×ˢ globe.set) (f := fun p => (p.2.1, pole p.1 p.2.2))
    ((PatchZ.lifts ?_).mono (Set.subset_univ _))
    (fun _ hp => ⟨trivial, pole_mem (l.trans hp.1.1) hp.1.1 hp.1.2 _⟩)
  zpatch

theorem liftSkin (l : 0 ≤ R) (hf : readsPlate R r f) :
    LiftsOn (fun u => skin u f) (Set.Icc R r) := by
  simp only [skin_eq, globe_eq]
  exact (.mul (.pow .id 2) (LiftsOn.integralZ_finite (liftPole l hf)))

theorem splitBulk (l : 0 ≤ R) (a : R ≤ s) (b : s ≤ r) (hf : readsPlate R r f) :
    bulk R r f = bulk R s f + bulk s r f := by
  refine (boxZ_add_k ?_).symm
  rw [Set.uIcc_of_le a, Set.uIcc_of_le b, Set.Icc_union_Icc_eq_Icc a b]
  exact liftSkin l hf

theorem boundBulk (l : 0 ≤ R) (a : R ≤ r) (b : r ≤ 1) (hf : readsPlate R r f)
    {p : ℝ} (h : ∀ θ x, x ∈ shell R r → Price p (f θ x)) :
    Price p (bulk R r f) := by
  rw [← zero_add p]
  refine price_integralZ_finite ?_ ?_ (fun u hu => ?_)
  · rw [boxZ_mass_k]
    zprice +sign [l,a,b]
  · rw [boxK a]
    exact liftSkin l hf
  rw [boxK a] at hu
  rw [skin_eq, globe_eq, ← zero_add p]
  refine Price.mul ?_ ?_
  · zprice +sign [l.trans hu.1, hu.2.trans b]
  rw [← zero_add p]
  refine price_integralZ_finite globe_mass ?_
    (fun _ _ => h _ _ (pole_mem (l.trans hu.1) hu.1 hu.2 _))
  exact (liftPole l hf).comp ((LiftsOn.const u).pair .id)
    (fun _ hx => ⟨hu,hx⟩)

abbrev ann (R r : K) := {x : KV 3 | krad x ∈ Set.Icc R r}
theorem compact_ann (R r : K) : CompactZ (ann R r) := Brush.compact_annulus ..

theorem tx_mem {t : K} {x : KV 3} :
    ktx t x ∈ shell R r ↔ x ∈ ann R r := by
  simp [shell, ann]

def cut (U : Set K) (R r : K) := {x | x ∈ shell R r ∧ x 0 ∈ U}

theorem compact_cut {U : Set K} (hu : CompactZ U) (R r) : CompactZ (cut U R r) := by
  have : cut U R r = (Function.uncurry ktx) '' (U ×ˢ ann R r) := by
    ext x
    constructor
    · rintro ⟨a,b⟩
      exact ⟨(x 0,ksp x), ⟨b,a⟩, ktx_ksp _⟩
    · rintro ⟨⟨t,y⟩, ⟨a,b⟩, rfl⟩
      exact ⟨tx_mem.mpr b, by simpa using a⟩
  rw [this]
  exact (hu.prod (compact_ann ..)).image
    ((PatchZ.lifts (by zpatch)).mono (Set.subset_univ _))

theorem crop_shell (R r : K) : CroppedZ (shell R r) := by
  intro p x
  obtain ⟨U,c,_,m⟩ := CroppedZ.univ p (x 0)
  refine ⟨_, compact_cut c R r, fun _ h => h.1, fun y h => ⟨h.1, m ⟨trivial, ?_⟩⟩⟩
  exact (show High p (y-x) from h.2).apply 0

theorem crop (R r : K) : CroppedZ (plate R r) :=
  .prod .univ (crop_shell _ _)

abbrev faces (R r : K) (f : TField K) : Prop :=
  PatchZ (Function.uncurry f) (plate R r)

theorem faces_read (h : faces R r f) : readsPlate R r f :=
  h.liftsOn (crop _ _)

/-! ## The phase work pairing -/

theorem difPhase {X A S : Type} [Reps A S] [Arcs A] [AddCommGroup A] [Module K A]
    [Prices A] [Cart A]
    {g : Phase → X → A} {x : X} (hg : PatchZ (fun θ => g θ x) Set.univ)
    (θ b : Phase) :
    HasDifZ (fun t : K => g (θ + t • b) x) 0 1 (dPhase b g θ x) := by
  rw [dPhase, ← difZ_line]
  exact (PatchZ.holAt (by zpatch [hg]) (Set.mem_univ _)).hasDifZ _

section
variable {g h j : LabTen} {U : Set (KV 4)} {x : KV 4}

theorem d_phase (hg : SmoothT g U) (hx : x ∈ U) (θ b : Phase) :
    HasDifZ (fun ϕ => g ϕ x) θ b (dPhase b g θ x) := by
  rw [← hasDifZ_line_iff]
  exact difPhase (hg.patchZ.left (fun _ _ => ⟨trivial, hx⟩)) θ b

def source (b : Phase) (g h : LabTen) : TField K :=
  fun θ x => EE.pair (h θ x) (dPhase b g θ x)

theorem sourceZ (hg : SmoothT g U) (hh : SmoothT h U) (b) :
    PatchZ (Function.uncurry (source b g h)) (Set.univ ×ˢ U) := by
  zpatch [hg.patchZ,hh.patchZ] unfolding [source, EE.pair, dPhase]
  exact fun _ hx => hx

theorem pp_left (l : 0 ≤ R) (u : R ≤ 1) (h : LabTen) (b : Phase) :
    LinearHere (fun g => SmoothT g (shell R 1)) (fun g => phasePair R g h b) where
  contains_zero := .zero
  contains_neg := SmoothT.neg
  add {g j} a d := by
    unfold phasePair
    rw [← bulk_add]
    refine bulk_through l u fun θ x hx => ?_
    rw [← pair_add_r]
    exact congrArg (EE.pair _) ((d_phase a hx θ b).add (d_phase d hx θ b)).difZ
  smul a c := by
    rw [smul_eq_mul]
    unfold phasePair
    rw [← bulk_scale]
    refine bulk_through l u fun θ x hx => ?_
    rw [← pair_scale_r]
    exact congrArg (EE.pair _) ((d_phase a hx θ b).const_smul c).difZ

theorem pp_right (l : 0 ≤ R) (u : R ≤ 1) (g : LabTen) (b : Phase) :
    LinearHere (fun h => SmoothT h (shell R 1)) (fun h => phasePair R g h b) where
  contains_zero := .zero
  contains_neg := SmoothT.neg
  add _ _ := by
    unfold phasePair
    rw [← bulk_add]
    exact bulk_through l u fun _ _ _ => pair_add_l ..
  smul _ c := by
    rw [smul_eq_mul]
    unfold phasePair
    rw [← bulk_scale]
    exact bulk_through l u fun _ _ _ => pair_scale_l ..

theorem shell_sub (l : R ≤ r) (m : u ≤ s) : shell r u ⊆ shell R s :=
  fun _ hx => ⟨l.trans hx.1, hx.2.trans m⟩

theorem rim_drop {b} (l : 0 ≤ R) (m : R ≤ s) (u : s ≤ 1)
    (hg : SmoothT g (shell R 1)) (hh : SmoothT h (shell R 1))
    (e : ∀ θ, Set.EqOn (dPhase b g θ) 0 (shell R s)) :
    phasePair R g h b = phasePair s g h b := by
  refine (splitBulk l m u (faces_read (sourceZ hg hh b))).trans ?_
  have z : bulk R s (source b g h) = 0 := by
    refine (bulk_through l m ?_).trans (bulk_zero ..)
    intro θ x hx
    rw [source, e θ hx, Pi.zero_apply, pair_zero_r]
  rw [z, zero_add]; rfl

theorem rim_work {b} (l : 0 ≤ R) (m : R ≤ r) (n : r ≤ s) (u : s ≤ 1)
    (hh : SmoothT h (shell R 1)) (hj : SmoothT j (shell r 1))
    (hg : SmoothT g (shell R 1))
    (d : ∀ θ, Set.EqOn (h θ) (j θ) (shell s 1))
    (e : ∀ θ, Set.EqOn (dPhase b g θ) 0 (shell R s)) :
    phasePair R g h b = phasePair r g j b := by
  rw [rim_drop l (m.trans n) u hg hh e,
    rim_drop (l.trans m) n u (hg.mono (shell_sub m le_rfl)) hj
      (fun θ => (e θ).mono (shell_sub m le_rfl))]
  exact bulk_through (l.trans (m.trans n)) u fun θ _ hx => by rw [d θ hx]
end

end

/-! ## Assembly of the linear rules -/

theorem giveLinear : LinearTheory where
  sub_field := Brush.sub_field
  add_var := Brush.add_var
  var_add := Brush.var_add
  var_smul := Brush.var_smul
  clean_zero := Brush.clean_zero
  clean_add := Brush.clean_add
  clean_smul := Brush.clean_smul
  coef_linear := Brush.coef_linear
  dDrive_add := Brush.dDrive_add
  dDrive_smul := Brush.dDrive_smul
  dmom_linear := Brush.dmom_linear
  divB_linear := Brush.divB_linear
  linMomIn_linear := Brush.linMomIn_linear
  linRes_linear := Brush.linRes_linear
  wAxle_smul := Brush.wAxle_smul
  wAxle_smul_left := Brush.wAxle_smul_left
  coef_invt := Brush.coef_invt
  bg_fit h := Brush.bg_fit h
  bg_clean h := Brush.bg_clean h
  bg_res h := Brush.bg_res h
  bg_drive h := Brush.bg_drive h
  bg_mom h := Brush.bg_mom h
  bg_radial := Brush.bg_radial
  push_pull := Brush.push_pull
  pull_push := Brush.pull_push
  pull_var h := Brush.pull_var h
  push_var := Brush.push_var
  pull_radial := Brush.pull_radial
  pull_dDrive := Brush.pull_dDrive
  pull_dmom h := Brush.pull_dmom h
  pairW_linear_left _ := pairW_linear _
  pairW_comm := pairW_flip
  pairW_price := pairW_bound
  bulk_congr l u h := bulk_through l u (fun θ _ hx => h θ hx)
  bulk_linear _ _ := linearBulk _ _
  bulk_split := splitBulk
  bulk_price l a b hf := boundBulk l a b hf
  skin_congr l h := skin_through l (fun θ _ hx => h θ hx)
  skin_linear _ := linearSkin _
  phasePair_linear_left l u _ := pp_left l u _
  phasePair_linear_right l u _ := pp_right l u _
  phasePair_rim l m n := rim_work l m n

/-! ## Differentiating -/

variable [Request] [Design] [Block] [Loom]

section
variable {A S : Type} [Reps A S] [Arcs A] [KClose A]

theorem difInt {μ : MeasureZ A} [μ.Finite] {f : K → A → K} {t : K} {g : A → K}
    (hf : PatchZ (Function.uncurry f) ({t} ×ˢ μ.set))
    (hd : ∀ x ∈ μ.set, HasDifZ (fun s => f s x) t 1 (g x)) :
    HasDifZ (fun s => integralZ μ (f s)) t 1 (integralZ μ g) := by
  obtain ⟨w,h⟩ := hf.smoothZ ((CompactZ.singleton t).prod μ.compact_set)
  rw [integralZ_congr' (g := fun x => difZ (fun s => f s x) t 1)
    (fun x hx => (hd x hx).difZ.symm)]
  refine hasDifZ_integralZ_finite_hol (D := kBall w t) ?_ ?_ ?_ _
  · exact fun _ hx => (h.left (s := {t}) (fun _ hy => ⟨hy,hx⟩)).hol t rfl
  · intro y hy
    exact (h.thick.right (fun x hx =>
      ⟨(t,x), ⟨rfl,hx⟩, mem_kBall_prod.mpr ⟨hy, mem_kBall⟩⟩)).liftsOn
  · exact ⟨w, .rfl⟩
end

-- PatchZ on families of fields

variable {X T : Type} [Reps X T] [Arcs X] [KClose X] [KModel X] {U : Set X}

scoped macro "Pack " f:term:max ppSpace U:term:max ppSpace s:term:max : term =>
  `(PatchZ (fun p : _ × _ × _ => $f p.1 p.2.1 p.2.2) ($U ×ˢ $s))

@[scoped zpatch] theorem patchWhole {f : X → WField K}
    (hf : Pack f U Set.univ) :
    PatchZ (fun u => wholeW (f u)) U := by
  simp only [globe_eq]
  exact PatchZ.integralZ (PatchZ.mono hf (Set.prod_mono .rfl (Set.subset_univ _)))

theorem difWhole {f : K → WField K} {t : K} {g : WField K}
    (hf : Pack f {t} Set.univ)
    (hd : ∀ θ x, HasDifZ (fun s => f s θ x) t 1 (g θ x)) :
    HasDifZ (fun s => wholeW (f s)) t 1 (wholeW g) := by
  simp only [globe_eq]
  exact difInt (PatchZ.mono hf (Set.prod_mono .rfl (Set.subset_univ _))) (fun _ _ => hd _ _)

variable {R r t : K}

theorem patchSkin {f : X → TField K} (l : 0 ≤ r)
    (hf : Pack f U (plate r r)) :
    PatchZ (fun u => skin r (f u)) U := by
  simp only [skin_eq]
  zpatch [hf]
  exact fun _ h => ⟨h.1,trivial,at_mem l _⟩

theorem difSkin {f : K → TField K} {g : TField K} (l : 0 ≤ r)
    (hf : Pack f {t} (plate r r))
    (hd : ∀ θ x, x ∈ shell r r → HasDifZ (fun s => f s θ x) t 1 (g θ x)) :
    HasDifZ (fun s => skin r (f s)) t 1 (skin r g) := by
  simp only [skin_eq]
  refine HasDifZ.const_smul (difWhole ?_ ?_) _
  · zpatch [hf]
    exact fun _ h => ⟨h.1,trivial,at_mem l _⟩
  · exact fun _ _ => hd _ _ (at_mem l _)

theorem skin_bulk {f : X → TField K} (l : 0 ≤ R) (m : R ≤ r)
    (hf : Pack f U (plate R r)) :
    PatchZ (fun p => skin p.2 (f p.1)) (U ×ˢ (boxZ R r).set) := by
  rw [boxK m]
  simp only [skin_eq]
  zpatch [hf]
  exact fun _ h => ⟨h.1.1,trivial,pole_mem (l.trans h.1.2.1) h.1.2.1 h.1.2.2 _⟩

theorem patchBulk {f : X → TField K} (l : 0 ≤ R) (m : R ≤ r)
    (hf : Pack f U (plate R r)) :
    PatchZ (fun u => bulk R r (f u)) U :=
  PatchZ.integralZ (skin_bulk l m hf)

theorem difBulk {f : K → TField K} {g : TField K} (l : 0 ≤ R) (m : R ≤ r)
    (hf : Pack f {t} (plate R r))
    (hd : ∀ θ x, x ∈ shell R r → HasDifZ (fun s => f s θ x) t 1 (g θ x)) :
    HasDifZ (fun s => bulk R r (f s)) t 1 (bulk R r g) := by
  refine difInt (skin_bulk l m hf) fun u hu => ?_
  rw [boxK m] at hu
  refine difSkin (l.trans hu.1) (hf.mono ?_) (fun θ x hx => hd θ x (through_shell hx hu))
  exact Set.prod_mono .rfl (Set.prod_mono .rfl (shell_sub hu.1 hu.2))

theorem radialSkin {f : TField K} (l : 0 ≤ R)
    (hf : PatchZ (Function.uncurry f) (plate R r)) :
    PatchZ (fun u => skin u f) (Set.Icc R r) := by
  simp only [skin_eq]
  zpatch [hf]
  exact fun _ h => ⟨trivial, pole_mem (l.trans h.1.1) h.1.1 h.1.2 _⟩

/-- A regular replacement for a bulk integral with varying outer radius. -/
def wedge (R : K) (f : TField K) (t : K) :=
  (t-R) * ∫ᶻ x, skin (R + (t-R)*x) f ∂unitZ

theorem onto_unit (a b x : K) : Cart.boxMap a b x = a + (b-a)*x := by
  rfl

theorem patchWedge (l : 0 ≤ R) {f} (hf : faces R r f) :
    PatchZ (wedge R f) (Set.Icc R r) := by
  zpatch [radialSkin l hf] unfolding [wedge]
  rintro ⟨t,x⟩ ⟨ht,hx⟩
  have := Cart.mapsTo_boxMap R t hx
  rw [onto_unit, boxK ht.1] at this
  exact Set.Icc_subset_Icc_right ht.2 this

theorem wedge_eq (l : 0 ≤ R) {f} (hf : faces R r f) (ht : t ∈ Set.Icc R r) :
    bulk R t f = wedge R f t := by
  unfold bulk
  rw [boxZ_eq_unitZ, Cart.content_k]
  · simp only [onto_unit]
    rfl
  · rw [boxK ht.1]
    exact (liftSkin l (faces_read hf)).mono (Set.Icc_subset_Icc_right ht.2)

theorem iterInt {μ : MeasureZ X} [μ.Finite] {f : K → X → K} (n : ℕ)
    (hf : PatchZ (Function.uncurry f) ({t} ×ˢ μ.set)) :
    iterZ n (fun s => integralZ μ (f s)) t (fun _ => 1) =
      ∫ᶻ x, iterZ n (fun s => f s x) t (fun _ => 1) ∂μ := by
  induction n generalizing t with
  | zero => rfl
  | succ n ih =>
    let F (s : K) (x : X) := iterZ n (fun y => f y x) s (fun _ => 1)
    have p : PatchZ (Function.uncurry F) ({t} ×ˢ μ.set) := by
      zpatch [hf] unfolding [F]
      exact fun _ h => h
    simp only [iterZ_succ]
    refine (difZ_congr (g := fun s => integralZ μ (F s)) ?_ _).trans
      (difInt p (fun x hx => ?_)).difZ
    · obtain ⟨w,h⟩ := hf.smoothZ ((CompactZ.singleton t).prod μ.compact_set)
      refine ⟨w, fun u hu => ih (h.thick.patchZ.mono ?_)⟩
      rintro ⟨v,x⟩ ⟨rfl : v = u,hx⟩
      exact ⟨(t,x),⟨rfl,hx⟩, mem_kBall_prod.mpr ⟨hu,mem_kBall⟩⟩
    · exact ((p.left (s := {t}) (fun _ h => ⟨h,hx⟩)).holAt (x := t) rfl).hasDifZ 1

theorem coeffWhole (n : ℕ) {f : K → WField K} (hf : Pack f {0} Set.univ) :
    coeffZ (fun s => wholeW (f s)) n =
      wholeW (fun θ x => coeffZ (fun s => f s θ x) n) := by
  simp only [coeffZ, globe_eq, integralZ_smul]
  rw [iterInt]
  exact hf.mono (Set.prod_mono .rfl (Set.subset_univ _))

/-! ## Translation and rotation -/

theorem box_period {w : K} {f : K → K} (h : Lifts f) (p : ∀ t, f (t+w) = f t)
    (s : K) :
    (∫ᶻ t in 0..w, f (t+s)) = integralZ (boxZ 0 w) f := by
  have aux := boxZ_translate (a := 0) (b := s) (t := w) (h.mono (Set.subset_univ _))
  simp only [p, zero_add, add_comm s w] at aux
  rw [boxZ_translate (h.mono (Set.subset_univ _)), zero_add]
  have e (b) := boxZ_add_k (a := 0) (b := b) (c := w+s) (h.mono (Set.subset_univ _))
  linear_combination e s - e w - aux

variable {f : WField K}

theorem whole_phase (hf : PatchZ (Function.uncurry f) Set.univ)
    (hp : ∀ x, Phase.Per (fun θ => f θ x)) (φ : Phase) :
    wholeW (fun θ x => f (θ+φ) x) = wholeW f := by
  let g θ := ∫ᶻ t, (∫ᶻ v, f θ (t,v) ∂kArea2) ∂unitTime
  refine Phase.haar_translate (f := g) (PatchZ.lifts ?_) ?_ φ
  · zpatch [hf] unfolding [g]
  · intro θ j hj
    exact integralZ_congr' (fun _ _ => integralZ_congr' (fun _ _ => hp _ θ j hj))

theorem whole_time (hf : PatchZ (Function.uncurry f) Set.univ)
    (hp : ∀ θ t v, f θ (t+2*K.pi,v) = f θ (t,v)) (s : K) :
    wholeW (fun θ x => f θ (x.1+s,x.2)) = wholeW f := by
  refine integralZ_congr' (fun θ _ =>
    box_period (f := fun t => ∫ᶻ v, f θ (t,v) ∂kArea2)
      (PatchZ.lifts (by zpatch [hf])) (fun t => integralZ_congr' (fun _ _ => hp ..)) s)

theorem whole_spin (hf : PatchZ (Function.uncurry f) Set.univ)
    (M : KMat 3 3) (g : KS2 → KS2) (rot : ∀ v, (g v).1 = M *ᵥ v.1) :
    wholeW (fun θ x => f θ (x.1,g x.2)) = wholeW f :=
  integralZ_congr' (fun θ _ => integralZ_congr' (fun t _ =>
    kArea_comp_matrix (f := fun v => f θ (t,v)) M g
      (PatchZ.lifts (by zpatch [hf])) rot))

theorem per_time (hp : PerW f) (θ t v) : f θ (t+2*K.pi,v) = f θ (t,v) := by
  simpa only [mul_one] using hp.time θ t v 1 .one

theorem whole_orbit (hf : PatchZ (Function.uncurry f) Set.univ)
    (hp : PerW f) (φ : Phase) (s : K)
    (M : KMat 3 3) (g : KS2 → KS2) (rot : ∀ v, (g v).1 = M *ᵥ v.1) :
    wholeW (fun θ x => f (θ+φ) (x.1+s,g x.2)) = wholeW f := by
  calc
    _ = wholeW (fun θ x => f (θ+φ) (x.1+s,x.2)) :=
      whole_spin (f := fun θ x => f (θ+φ) (x.1+s,x.2)) (by zpatch [hf]) M g rot
    _ = wholeW (fun θ x => f (θ+φ) x) :=
      whole_time (by zpatch [hf]) (fun _ => per_time hp _) s
    _ = _ := whole_phase hf hp.phase _

theorem skin_phase {f : TField K} (l : 0 ≤ r)
    (hf : PatchZ (Function.uncurry f) (plate r r))
    (hp : ∀ x, x ∈ shell r r → Phase.Per (fun θ => f θ x)) (φ : Phase) :
    skin r (fun θ x => f (θ+φ) x) = skin r f := by
  rw [skin_eq, skin_eq]
  refine congrArg (r^2 * ·) (whole_phase ?_ (fun x => hp _ (at_mem l x)) _)
  zpatch [hf]
  exact fun _ _ => ⟨trivial, at_mem l _⟩

theorem bulk_phase {f : TField K} (l : 0 ≤ R) (m : R ≤ r)
    (hf : PatchZ (Function.uncurry f) (plate R r))
    (hp : ∀ x, x ∈ shell R r → Phase.Per (fun θ => f θ x)) (φ : Phase) :
    bulk R r (fun θ x => f (θ+φ) x) = bulk R r f := by
  refine integralZ_congr' fun u hu => ?_
  rw [boxK m] at hu
  have s := shell_sub hu.1 hu.2
  exact skin_phase (l.trans hu.1) (hf.mono (Set.prod_mono .rfl s))
    (fun _ hx => hp _ (s hx)) _

/-! ## A stamped divergence theorem -/

section
variable {a b : K}

theorem near_pos {ι : Type} {l : Filter ι} {f : ι → K}
    (h : LimZ l f a) (p : 0 < a) : ∀ᶠ i in l, 0 < f i := by
  obtain ⟨w,q⟩ := exists_low p.ne'
  refine (h.high w).mono fun i hi => ?_
  zprice +sign [p,q,hi]

theorem near_left (p : a < t) : ∀ᶠ s in nhdsZ t, a < s :=
  (near_pos (LimZ.id.sub (.const a)) (sub_pos.mpr p)).mono fun _ => sub_pos.mp

theorem near_right (p : t < a) : ∀ᶠ s in nhdsZ t, s < a :=
  (near_pos ((LimZ.const a).sub .id) (sub_pos.mpr p)).mono fun _ => sub_pos.mp

theorem near_Icc (l : a < t) (m : t < b) : Set.Icc a b ∈ nhdsZ t :=
  ((near_left l).and (near_right m)).mono fun _ h => ⟨h.1.le,h.2.le⟩

theorem has_Icc {S : Set K} (h : S ∈ nhdsZ t) :
    ∃ a b, a < t ∧ t < b ∧ Set.Icc a b ⊆ S := by
  obtain ⟨w,q⟩ := h
  obtain ⟨p,m⟩ := exists_gt w
  refine ⟨t-mon p,t+mon p,sub_lt_self _ (mon_pos _),lt_add_of_pos_right _ (mon_pos _),
    fun s hs => q ?_⟩
  have k : -mon p ≤ s-t := by linarith [hs.1]
  have k' : s-t ≤ mon p := by linarith [hs.2]
  change High w (s-t)
  zprice +sign [m,k,k']
end

namespace Polar

theorem in_ann (l : 0 ≤ t) (h : t ∈ Set.Icc R r) (v : KS2) :
    t • v.1 ∈ ann R r :=
  tx_mem.mp (pole_mem l h.1 h.2 (0,v))

theorem thicken {x : KV 3} {w : ℝ} (l : 0 ≤ r) (h : High w (krad x-r)) :
    x ∈ kThick w (ann r r) := by
  let v := KSph.toSph x
  refine ⟨r • v.1,in_ann l ⟨le_rfl,le_rfl⟩ v, ?_⟩
  change High w (x - r • v.1)
  have p : Price 0 v.1 := by rw [← price_krad_iff, KSph.krad_val]; exact .one
  rw [show x - r • v.1 = (krad x-r) • v.1 from by
    rw [sub_smul, show krad x • v.1 = x from KSph.krad_smul_toSph _]]
  zprice [p,h]

abbrev Field := KV 3 → KV 3

def st (f : Field) (x : KV 3) : K :=
  ∑ i, difZ f x (Pi.single i 1) i

def sum (f : Field) (u : K) : K :=
  u^2 * ∫ᶻ v, st f (u • v.1) ∂kArea2

def flux (f : Field) (u : K) : K :=
  u^2 * ∫ᶻ v, v.1 ⬝ᵥ f (u • v.1) ∂kArea2

variable {f : Field}

theorem sum_box (l : 0 ≤ R) (m : R ≤ r) (hf : PatchZ f (ann R r)) :
    integralZ (boxZ R r) (sum f) = flux f r - flux f R :=
  kAnnulus_div (hf.smoothZ (compact_ann ..)) l m

theorem dif_flux (l : 0 < r) (hf : PatchZ f (ann r r)) :
    HasDifZ (flux f) r 1 (sum f r) := by
  obtain ⟨w,d⟩ := hf.smoothZ (compact_ann ..)
  obtain ⟨a,b,p,q,m⟩ := has_Icc (S := {s | 0 < s ∧ High w (s-r)})
    ((near_left l).and (LimZ.id.high w))
  have la := (m (Set.left_mem_Icc.mpr (p.trans q).le)).1.le
  have dp : PatchZ f (ann a b) := d.thick.patchZ.mono fun _ h => thicken l.le (m h).2
  have dz : PatchZ (sum f) (Set.Icc a b) := by
    zpatch [dp] unfolding [sum, st]
    exact fun _ _ _ h => in_ann (la.trans h.1.1) h.1 _
  have near := near_Icc p q
  have prim : HasDifZ (fun s => integralZ (boxZ a s) (sum f)) r 1 (sum f r) :=
    hasDifZ_primitive (dz.liftsOn (KModel.compactZ_Icc a b).croppedZ)
      (by rw [Set.uIcc_of_le p.le]; exact Set.Icc_subset_Icc_right q.le) near
  rw [← add_zero (sum f r)]
  refine (prim.add (.const (flux f a))).congr ?_
  exact mem_of_superset near fun s hs => by
    simp only [Set.mem_ofPred]
    rw [sum_box la hs.1 (dp.mono (fun _ h => ⟨h.1,h.2.trans hs.2⟩)), sub_add_cancel]

theorem tan_sum (l : 0 < r) (hf : PatchZ f (ann r r))
    (e : ∀ v : KS2, ∀ᶠ u in nhdsZ r, v.1 ⬝ᵥ f (u • v.1) = 0) :
    sum f r = 0 := by
  refine (dif_flux l hf).uniq ?_
  have eq (u) : flux f u = ∫ᶻ v, u^2 * (v.1 ⬝ᵥ f (u • v.1)) ∂kArea2 := by
    rw [flux, integralZ_const_mul]
  rw [funext eq, ← integralZ_zero kArea2]
  refine difInt ?_ (fun v _ => (HasDifZ.const 0).congr
    ((e v).mono fun u h => by simp only [h, mul_zero]))
  zpatch [hf]
  rintro ⟨u,v⟩ ⟨rfl : u = r,_⟩
  exact in_ann l.le ⟨le_rfl,le_rfl⟩ _
end Polar

abbrev Job := TField (KV 4)
def leak (ν : Phase) (j : Job) := stamped ν WAction.Skin.divergence j

structure Current (j : Job) (s : Set (KV 4)) extends PerT j s where
  patch : PatchZ (Function.uncurry j) (Set.univ ×ˢ s)

namespace Current

abbrev station := Phase.haar.prod unitTime

def spaceField (j : Job) (p : Phase × K) : Polar.Field :=
  fun y => space (j p.1 (ktx p.2 y))

variable {j : Job} {s : Set (KV 4)}

theorem mono {s' : Set (KV 4)} (h : Current j s) (m : s' ⊆ s) :
    Current j s' :=
  ⟨h.toPerT.mono m,h.patch.mono (Set.prod_mono .rfl m)⟩

theorem space_patch (h : Current j (shell R r)) (p) :
    PatchZ (spaceField j p) (ann R r) := by
  zpatch [h.patch] unfolding [spaceField]
  exact fun _ hm => ⟨trivial, tx_mem.mpr hm⟩

def speedTerm (ν : Phase) (j : Job) (θ : Phase) (t : K) (y : KV 3) (u : K) : K :=
  j (θ + u • ν) (ktx (t+u) y) 0

variable (ν : Phase)

theorem tx_line0 (u t : K) (y : KV 3) :
    ktx t y + u • Pi.single 0 1 = ktx (t+u) y := by
  ext i
  cases i using Fin.cases <;> simp

theorem tx_line (u t : K) (y : KV 3) (i : Fin 3) :
    ktx t y + u • Pi.single i.succ 1 = ktx t (y + u • Pi.single i 1) := by
  ext k
  cases k using Fin.cases <;> simp [Pi.single_apply]

theorem split (h : Current j (shell R r)) {y} (hy : y ∈ ann R r) (θ t) :
    leak ν j θ (ktx t y) =
      difZ (speedTerm ν j θ t y) 0 1 + Polar.st (spaceField j (θ,t)) y := by
  rw [leak, stamped_apply, WAction.Skin.divergence, Fin.sum_univ_succ]
  refine congrArg₂ (· + ·) ?_ (Finset.sum_congr rfl (fun i _ => ?_))
  · change difZ _ _ (Pi.single 0 1) = _
    exact difZ_congr_line (Eventually.of_forall fun u => by
      simp [tx_line0, stamp_apply, speedTerm, add_smul, ← add_assoc])
  · rw [← (((h.space_patch _).holAt hy).hasDifZ _).apply i |>.difZ]
    change difZ _ _ (Pi.single i.succ 1) = _
    exact difZ_congr_line (Eventually.of_forall fun u => by
      simp [tx_line, stamp_apply]; rfl)

theorem speed_zero (l : 0 ≤ r) (h : Current j (shell r r)) :
    wholeW (fun θ x => difZ (speedTerm ν j θ x.1 (r • x.2.1)) 0 1) = 0 := by
  let f (θ) (x : KCyl) := j θ (pole r x) 0
  have pf : PatchZ (Function.uncurry f) Set.univ := by
    zpatch [h.patch] unfolding [f]
    exact fun _ _ => ⟨trivial, at_mem l _⟩
  have per : PerW f := {
    phase x θ i hi := congrFun (h.phase _ (at_mem l _) θ i hi) _
    time θ t v i hi := congrFun (h.time _ _ _ (at_mem l (t,v)) i hi) _
  }
  let g (u : K) θ (x : KCyl) := f (θ + u • ν) (x.1+u,x.2)
  have pg : Pack g {0} Set.univ := by zpatch [pf] unfolding [g]
  refine (difWhole pg (fun θ x => ?_)).uniq ?_
  · exact ((pg.left (s := {0}) (a := (θ,x)) (fun _ e => ⟨e,trivial⟩)).holAt
      (x := 0) rfl).hasDifZ _
  · rw [show (fun u => wholeW (g u)) = fun _ => wholeW f from
      funext fun u => whole_orbit pf per _ _ 1 id (by simp)]
    exact .const _

theorem station_eq (g : WField K) (c : K) :
    c * wholeW g =
      ∫ᶻ p, c * ∫ᶻ v, g p.1 (p.2,v) ∂kArea2 ∂station := by
  rw [integralZ_const_mul, station, integralZ_prod]
  rfl

theorem leak_skin (l : 0 ≤ r) (h : Current j (shell r r)) :
    skin r (leak ν j) = ∫ᶻ p, Polar.sum (spaceField j p) r ∂station := by
  rw [skin_eq, show (fun θ x => leak ν j θ (pole r x)) = fun θ x =>
    difZ (speedTerm ν j θ x.1 (r • x.2.1)) 0 1 +
      Polar.st (spaceField j (θ,x.1)) (r • x.2.1) from
    funext fun _ => funext fun _ => h.split ν (Polar.in_ann l ⟨le_rfl,le_rfl⟩ _) _ _,
    wholeW_add, h.speed_zero ν l, zero_add, station_eq]
  rfl

end Current

def outward (x : KV 4) := -conormal x

theorem outward_pole (l : 0 < r) (x : KCyl) :
    outward (pole r x) = ktx 0 x.2.1 := by
  rw [outward, conormal, pole_radius l.le, pole, sp_tx, smul_smul,
    neg_mul, inv_mul_cancel₀ l.ne', neg_one_smul, ← ktx_neg, neg_zero, neg_neg]

theorem outward_flux (l : 0 < r) (x : KCyl) (y : KV 4) :
    outward (pole r x) ⬝ᵥ y = x.2.1 ⬝ᵥ space y := by
  rw [outward_pole l]
  simpa using! ktx_dotProduct 0 (y 0) x.2.1 (ksp y)

namespace Current

theorem station_flux (l : 0 ≤ r) (j : Job) :
    skin r (fun θ x => outward x ⬝ᵥ j θ x) =
      ∫ᶻ p, Polar.flux (spaceField j p) r ∂station := by
  rcases l.eq_or_lt with e | h
  · subst r
    simp [skin_at_zero, Polar.flux]
  · rw [skin_eq]
    simp only [outward_flux h]
    rw [station_eq]
    rfl

variable {j : Job}

theorem stokes (l : 0 ≤ R) (m : R ≤ r) (h : Current j (shell R r)) (ν : Phase) :
    bulk R r (leak ν j) =
      skin r (fun θ x => outward x ⬝ᵥ j θ x) -
      skin R (fun θ x => outward x ⬝ᵥ j θ x) := by
  rw [station_flux l, station_flux (l.trans m), ← integralZ_sub]
  simp only [← Polar.sum_box l m (h.space_patch _)]
  rw [integralZ_swap_finite]
  · refine integralZ_congr' fun u hu => ?_
    rw [boxK m] at hu
    exact (h.mono (shell_sub hu.1 hu.2)).leak_skin ν (l.trans hu.1)
  · refine (PatchZ.smoothZ ?_ (station.compact_set.prod (boxZ R r).compact_set)).liftsOn
    rw [boxK m]
    zpatch [h.patch] unfolding [Polar.sum, Polar.st, spaceField]

    exact fun _ _ _ hx => ⟨trivial,
      tx_mem.mpr (Polar.in_ann (l.trans hx.1.2.1) hx.1.2 _)⟩

theorem tangent (l : 0 < r) (h : Current j (shell r r)) (ν : Phase)
    (tan : ∀ θ x, x ∈ shell r r →
      ∀ᶠ y in nhdsZ x, outward y ⬝ᵥ stamp ν j θ y = 0) :
    skin r (leak ν j) = 0 := by
  rw [h.leak_skin ν l.le]
  refine (integralZ_congr' ?_).trans (integralZ_zero _)
  rintro ⟨θ,t⟩ -
  refine Polar.tan_sum l (h.space_patch (θ,t)) (fun v => ?_)
  have ht := tan (θ-t • ν) _ (at_mem l.le (t,v))
  have lim : LimZ (nhdsZ r) (fun u => pole u (t,v)) (pole r (t,v)) := by
    exact contAtZ_iff_limZ.mp (PatchZ.holAt (by zpatch) (Set.mem_univ _)).contAtZ
  refine ((near_left l).and (lim.tendsto.eventually ht)).mono fun u hu => ?_
  have e : outward (pole u (t,v)) ⬝ᵥ stamp ν j _ (pole u (t,v)) = 0 := hu.2
  rw [outward_flux hu.1, stamp_apply, show pole u (t,v) 0 = t from by simp [pole],
    sub_add_cancel] at e
  exact e

end Current

end Wave.Lab.Weigh
end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Wave.Lab.Weigh.giveLinear

/-! ## Part: Uniform -/

namespace Wave.Lab.Weigh

open Filter ZoomCalc Ext
open scoped Matrix ZFast

variable [Environment]
variable [Request] [Design] [Block] [Loom]

variable {R r u : K} {w : ℝ} {A S : Type}

section
variable {X T : Type} [Reps X T] [Arcs X] [KClose X] [KModel X] {U : Set X}

theorem lift_thicker [Reps A S] [Arcs A] {f : X → A}
    (h : PatchZ f (kThick w U)) (c : CroppedZ U) {v : ℝ} (p : w < v) :
    LiftsOn f (kThick v U) := by
  cases isEmpty_or_nonempty X
  · simpa only [Set.eq_empty_of_isEmpty] using
      (h .empty (Set.empty_subset _)).liftsOn
  let x : X := Classical.ofNonempty
  obtain ⟨d,l,_,e⟩ := KModel.has_dist X
  refine LiftsOn.of_price_comp ((LiftsOn.id.pair (.const x)).post l) (fun a => ?_)
  obtain ⟨b,b₀⟩ := exists_lt (min a v)
  obtain ⟨_,c',m,t⟩ := c b x
  obtain ⟨_,k,s,s'⟩ := KModel.sandwich c' p
  refine (h k (s'.trans (kThick_mono m))).liftsOn.mono ?_
  rintro y ⟨⟨z,hz,g⟩,d₀⟩
  exact s ⟨z,t ⟨hz,kBall_trans (kBall_anti (lt_min_iff.mp b₀).2.le (kBall_symm g))
    ⟨a, (lt_min_iff.mp b₀).1, (e ..).mp d₀⟩⟩,g⟩

theorem compact_pos {f : X → K} (h : PatchZ f U) (c : CompactZ U)
    (p : ∀ x ∈ U, 0 < f x) :
    ∀ᶠ v in atTop, ∀ y ∈ kThick v U, 0 < f y := by
  obtain ⟨q,l⟩ := (h.smoothZ c).exists_low c (fun x hx => (p x hx).ne')
  obtain ⟨_,d⟩ := h.smoothZ c
  obtain ⟨w,_,m⟩ := KModel.mapsTo_ball c d.lifts q
  refine (eventually_ge_atTop w).mono ?_
  rintro v hv y ⟨x,hx,g⟩
  have : High q (f y - f x) := m x hx (kBall_anti hv g)
  zprice +sign [this,l x hx,p x hx]

theorem folded [Reps A S] [Arcs A] {f : X → A} {s : Set X}
    (h : PatchZ f (kThick w U)) (c : CroppedZ U)
    (m : CompactZ s) (d : s ⊆ U)
    (fold : ∀ x ∈ U, ∃ g : X → X, Hol g Set.univ ∧ g x ∈ s ∧
      (∀ r, Set.MapsTo g (kBall r x) (kBall r (g x))) ∧
      (∀ y ∈ kBall w x, f (g y) = f y)) :
    SmoothZ f U := by
  obtain ⟨q,a,b⟩ := ((eventually_gt_atTop w).and
    (h m (d.trans subset_kThick)).eventually).exists
  refine ⟨q,lift_thicker h c a,fun x hx => ?_⟩
  obtain ⟨g,hg,hx',t,e⟩ := fold x hx
  exact ((b.hol _ hx').comp (hg.mono (Set.subset_univ _)) (t _)).congr
    (fun _ hy => e _ (kBall_anti a.le hy))

end

/-! ## Folding -/

abbrev band := Set.Icc (0 : K) (2*K.pi)
abbrev cell (R r : K) := Phase.cube ×ˢ cut band R r
abbrev cellW := Phase.cube ×ˢ (band ×ˢ (Set.univ : Set KS2))

theorem cell_compact (R r) : CompactZ (cell R r) :=
  Phase.cube_compact.prod (compact_cut (KModel.compactZ_Icc ..) ..)

theorem cellW_compact : CompactZ cellW :=
  Phase.cube_compact.prod ((KModel.compactZ_Icc ..).prod (compactZ_ksph 2))

theorem cell_sub : cell R r ⊆ plate R r := fun _ h => ⟨trivial,h.2.1⟩

theorem to_cell (θ : Phase) (t : K) :
    ∃ d s, Lap d 0 ∧ Lap 0 s ∧ θ+d ∈ Phase.cube ∧ t+s ∈ band := by
  obtain ⟨k,hk,m⟩ := Phase.reduce θ
  obtain ⟨i,h,l,u⟩ := IntK.exists_floor (t / (2*K.pi))
  refine ⟨_,_,Lap.phase k hk,Lap.time (-i) h.neg,m,?_⟩
  have p : 0 < (2 : K)*K.pi := mul_pos (by norm_num) K.pi_pos
  rw [le_div_iff₀ p] at l
  rw [div_lt_iff₀ p] at u
  constructor <;> linarith

def slideT (d : Phase) (s : K) (p : Phase × KV 4) := (p.1+d, p.2 + ktx s 0)

theorem to_cellT {p} (hp : p ∈ plate R r) :
    ∃ d s, Lap d 0 ∧ Lap 0 s ∧ slideT d s p ∈ cell R r := by
  obtain ⟨d,s,i,j,c,b⟩ := to_cell p.1 (p.2 0)
  exact ⟨d,s,i,j,c,shell_move s hp.2, by simpa [slideT]⟩

theorem slideT_ball (d s p w) : Set.MapsTo (slideT d s) (kBall w p) (kBall w (slideT d s p)) := by
  intro y h
  obtain ⟨i,j⟩ := mem_kBall_prod.mp h
  refine mem_kBall_prod.mpr ⟨?_,ball_add _ j⟩
  change High w (y.1+d - (p.1+d))
  rw [add_sub_add_right_eq_sub]
  exact i

theorem slideT_hol (d s) : Hol (slideT d s) Set.univ :=
  fun _ h _ => ⟨fun i => (h.fst i).add (.const _), h.snd.add (.const _)⟩

variable {d : Phase} {s : K}

theorem per_slide {f : TField A} {U : Set (KV 4)}
    (h : PerT f U) (i : Lap d 0) (j : Lap 0 s)
    {p : Phase × KV 4} (hp : p.2 ∈ U) :
    f (slideT d s p).1 (slideT d s p).2 = f p.1 p.2 := by
  have e := h.step j (p.1+d) _ hp
  rw [add_zero] at e
  exact e.trans (by simpa using h.step i _ _ hp)

abbrev aisle (w : ℝ) (R r : K) := kThick w (shell R r)
abbrev floorT (w : ℝ) (R r : K) := (Set.univ : Set Phase) ×ˢ aisle w R r

theorem thick_plate : kThick w (plate R r) = floorT w R r := by
  unfold plate; rw [kThick_prod, kThick_univ]

theorem smoothT [Reps A S] [Arcs A] {f : TField A} (pe : PerT f (aisle w R r))
    (pa : PatchZ (Function.uncurry f) (floorT w R r)) :
    SmoothT f (shell R r) := by
  rw [← thick_plate] at pa
  refine ⟨pe.mono subset_kThick, folded pa (crop _ _) (cell_compact ..) cell_sub ?_⟩
  intro p hp
  obtain ⟨d,s,i,j,c⟩ := to_cellT hp
  exact ⟨_,slideT_hol ..,c,slideT_ball d s p,
    fun _ h => per_slide pe i j ⟨p.2,hp.2,(mem_kBall_prod.mp h).2⟩⟩

theorem smoothW [Reps A S] [Arcs A] {f : WField A} (pe : PerW f)
    (pa : PatchZ (Function.uncurry f) Set.univ) :
    SmoothW f := by
  refine ⟨pe,folded (w := 0) (pa.mono (Set.subset_univ _)) .univ
    cellW_compact (Set.subset_univ _) ?_⟩
  intro p _
  obtain ⟨d,s,i,j,c,b⟩ := to_cell p.1 p.2.1
  refine ⟨fun y => (y.1+d,y.2.1+s,y.2.2), ?_, ⟨c,b,trivial⟩, ?_, ?_⟩
  · exact fun _ h _ => ⟨fun i => (h.fst i).add (.const _),
      h.snd.fst.add (.const _), h.snd.snd⟩
  · intro w y h
    obtain ⟨e,a⟩ := mem_kBall_prod.mp h
    obtain ⟨g,k⟩ := mem_kBall_prod.mp a
    refine mem_kBall_prod.mpr ⟨?_,mem_kBall_prod.mpr ⟨?_,k⟩⟩
    · change High w (y.1+d - (p.1+d))
      rw [add_sub_add_right_eq_sub]
      exact e
    · change High w (y.2.1+s - (p.2.1+s))
      rw [add_sub_add_right_eq_sub]
      exact g
  · intro y _
    have e := pe.step j (y.1+d) y.2.1 y.2.2
    rw [add_zero] at e
    exact e.trans (by simpa using! pe.step i y.1 y.2.1 y.2.2)

theorem pos_aisle {f : TField K} (pf : PatchZ (Function.uncurry f) (plate R r))
    (per : PerT f (aisle w R r)) (pos : ∀ θ x, x ∈ shell R r → 0 < f θ x) :
    ∀ᶠ v in atTop, ∀ θ x, x ∈ aisle v R r → 0 < f θ x := by
  filter_upwards [compact_pos (pf.mono cell_sub) (cell_compact ..)
      (fun _ hp => pos _ _ (cell_sub hp).2),
    eventually_ge_atTop w] with v h l θ x hx
  obtain ⟨y,a,m⟩ := hx
  obtain ⟨d,s,i,j,c⟩ := to_cellT (p := (θ,y)) ⟨trivial,a⟩
  rw [← per_slide per i j (p := (θ,x)) ⟨_,a,kBall_anti l m⟩]
  exact h _ ⟨_,c,slideT_ball d s _ _ (mem_kBall_prod.mpr ⟨mem_kBall,m⟩)⟩

section
variable {X T : Type} [Reps X T] [Arcs X] [KClose X] [KModel X] {x : X}

theorem family_pos {f : X → TField K}
    (pf : Pack f {x} (plate R r))
    (p : ∀ θ y, y ∈ shell R r → 0 < f x θ y) :
    ∀ᶠ w in atTop, ∀ a ∈ kBall w x, PerT (f a) (shell R r) →
      ∀ θ y, y ∈ shell R r → 0 < f a θ y := by
  filter_upwards [compact_pos (pf.mono (Set.prod_mono .rfl cell_sub))
    ((CompactZ.singleton x).prod (cell_compact ..)) (by
      rintro ⟨x',b⟩ ⟨rfl : x' = x,c⟩
      exact p _ _ (cell_sub c).2)] with w h a ha g θ y hy
  obtain ⟨d,s,i,j,c⟩ := to_cellT (p := (θ,y)) ⟨trivial,hy⟩
  rw [← per_slide g i j (p := (θ,y)) hy]
  exact h (a,_) ⟨(x,_),⟨rfl,c⟩,mem_kBall_prod.mpr ⟨ha,mem_kBall⟩⟩

end

/-! ## Layers -/

/-- A layer is an unstamped symmetric field on a neighborhood of a shell. -/
structure Page (w : ℝ) (R r : K) (h : LabTen) extends PerT h (aisle w R r) where
  patch : PatchZ (Function.uncurry h) (floorT w R r)
  symm (θ x) (hx : x ∈ aisle w R r) : (h θ x).IsSymm

structure Layer (R r : K) (h : LabTen) : Prop where
  pages : ∀ᶠ w in atTop, Page w R r h

structure Anchor (R r : K) (g : LabTen) : Prop extends Layer R r g where
  det (θ x) (hx : x ∈ shell R r) : (g θ x).det ≠ 0

variable {g h j : LabTen} {x : KV 4} {σ : Speed}

theorem make_page (hw : ShellWidth w R r)
    (hr : RegularZ w (Function.uncurry h) (plate R r))
    (pe : PerT h (shell R r)) (sh : ∀ θ x, x ∈ shell R r → (h θ x).IsSymm) :
    Page w R r h := by
  refine ⟨pe.thick hw hr, by rw [← thick_plate]; exact hr.thick.patchZ, ?_⟩
  intro θ x hx
  refine hw.eqOn (f := fun y => (h θ y)ᵀ) ?_ (holT_right hr θ)
    (fun _ hy => sh _ _ hy) hx
  exact fun _ hy _ hz e i j => holT_right hr θ _ hy hz e j i

theorem make_layer (l : 0 ≤ R) (m : R < r) (ph : SmoothT h (shell R r))
    (sh : ∀ θ x, x ∈ shell R r → (h θ x).IsSymm) :
    Layer R r h := by
  constructor
  filter_upwards [eventually_shellWidth l m, ph.eventually_regular] with w a b
  exact make_page a b ph.toPerT sh

theorem _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Lab.FitG.anchor (p : FitG σ R g) : Anchor R 1 g :=
  ⟨make_layer p.radii.1 p.radii.2 p.toSmoothT p.symm,p.det⟩

theorem _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Lab.FitH.layer (p : FitH σ R h) : Layer R 1 h :=
  make_layer p.radii.1 p.radii.2 p.toSmoothT p.symm

theorem page_mem (hx : x ∈ shell R r) : x ∈ aisle w R r := subset_kThick hx

theorem page_near (hx : x ∈ shell R r) : aisle w R r ∈ nhdsZ x :=
  ⟨w,fun _ hy => ⟨_,hx,hy⟩⟩

namespace Layer

theorem smooth (p : Layer R r h) : SmoothT h (shell R r) :=
  let ⟨_,q⟩ := p.pages.exists
  smoothT q.toPerT q.patch

theorem patch (p : Layer R r h) : PatchZ (Function.uncurry h) (plate R r) :=
  p.smooth.patchZ

theorem lap (p : Layer R r h) (l : Lap d s) (ν θ : Phase) (hx : x ∈ shell R r) :
    MatchAt ν (θ+d) (x+ktx s 0) ν θ x h h :=
  let ⟨_,q⟩ := p.pages.exists
  q.toPerT.matchAt l ν θ (page_mem hx)

theorem stamp_sym (p : Layer R r h) (ν θ) (hx : x ∈ shell R r) :
    WAction.SymAt (stamp ν h θ) x := by
  obtain ⟨w,q⟩ := p.pages.exists
  refine ⟨p.smooth.nice_stamp ν θ hx, ?_⟩
  change ∀ᶠ y in nhdsZ x, _
  exact mem_of_superset (page_near (w := w) hx) (fun _ hy => q.symm _ _ hy)

theorem unstamped_sym (p : Layer R r h) (θ) (hx : x ∈ shell R r) :
    WAction.SymAt (h θ) x := by
  simpa using p.stamp_sym 0 θ hx

theorem mono (p : Layer R r h) {a b} (m : shell a b ⊆ shell R r) :
    Layer a b h := by
  refine ⟨p.pages.mono (fun w q => ?_)⟩
  have s : aisle w a b ⊆ aisle w R r := kThick_mono m
  exact ⟨q.toPerT.mono s,q.patch.mono (Set.prod_mono .rfl s),
    fun _ _ hx => q.symm _ _ (s hx)⟩
end Layer

namespace Anchor

theorem stamp_metric (p : Anchor R r g) (ν θ) (hx : x ∈ shell R r) :
    EE.Spot.IsMetricAt (stamp ν g θ) x :=
  ⟨(p.stamp_sym ν θ hx).nice, (p.stamp_sym ν θ hx).symm,p.det _ _ hx⟩

theorem unstamped_metric (p : Anchor R r g) (θ) (hx : x ∈ shell R r) :
    EE.Spot.IsMetricAt (g θ) x := by
  simpa using p.stamp_metric 0 θ hx

theorem mono (p : Anchor R r g) {a b} (m : shell a b ⊆ shell R r) :
    Anchor a b g :=
  ⟨p.toLayer.mono m,fun _ _ hx => p.det _ _ (m hx)⟩

end Anchor

theorem per_map {B : Type} {f : TField A} {U} (pf : PerT f U) (z : A → B) :
    PerT (fun θ x => z (f θ x)) U :=
  perT_of_step fun _ _ l _ _ hx => congrArg z (pf.step l _ _ hx)

theorem Anchor.aisle_det (p : Anchor R r g) :
    ∀ᶠ w in atTop, ∀ θ x, x ∈ aisle w R r → (g θ x).det ≠ 0 := by
  obtain ⟨_,q⟩ := p.pages.exists
  have e := pos_aisle (f := fun θ x => (g θ x).det^2) (p.patch.det.pow 2)
    (per_map q.toPerT (fun a => a.det^2))
    (fun _ _ hx => sq_pos_of_ne_zero (p.det _ _ hx))
  exact e.mono fun _ z θ x hx => sq_pos_iff.mp (z θ x hx)

theorem Layer.scale (p : Layer R r h) (c : K) : Layer R r (c • h) :=
  ⟨p.pages.mono fun _ q => ⟨per_map q.toPerT (c • ·),
    (PatchZ.const c).smul q.patch, fun _ _ hx => (q.symm _ _ hx).smul c⟩⟩

theorem Layer.plus (p : Layer R r h) (q : Layer R r j) : Layer R r (h+j) := by
  constructor
  filter_upwards [p.pages,q.pages] with w a b
  refine ⟨perT_of_step ?_, a.patch.add b.patch,
    fun _ _ hx => (a.symm _ _ hx).add (b.symm _ _ hx)⟩
  exact fun _ _ l _ _ hx => congrArg₂ (· + ·) (a.step l _ _ hx) (b.step l _ _ hx)

/-! ## Affine families -/

def bend (g h : LabTen) (t : K) := g + t • h

@[scoped simp] theorem bend_zero (g h : LabTen) : bend g h 0 = g := by simp [bend]

theorem bend_eq (g h : LabTen) (t θ x) :
    bend g h t θ x = g θ x + t • h θ x := rfl

section
variable {X T : Type} [Reps X T] [Arcs X] [KClose X] [KModel X] {U : Set X}

@[scoped zpatch] theorem patch_bend {a b : X → LabTen}
    {t : X → K} {θ : X → Phase} {y : X → KV 4}
    (ha : PatchZ (fun i => a i (θ i) (y i)) U)
    (hb : PatchZ (fun i => b i (θ i) (y i)) U)
    (p : PatchZ t U) :
    PatchZ (fun i => bend (a i) (b i) (t i) (θ i) (y i)) U :=
  ha.add (p.smul hb)
end

theorem Layer.bent (p : Layer R r g) (q : Layer R r h) (t) :
    Layer R r (bend g h t) :=
  p.plus (q.scale t)

theorem Anchor.bending (p : Anchor R r g) (q : Layer R r h) :
    ∀ᶠ t in nhdsZ 0, Anchor R r (bend g h t) := by
  let f := fun t θ x => (bend g h t θ x).det^2
  have z : Pack f {0} (plate R r) := by
    zpatch [p.patch,q.patch] unfolding [f]
    exact fun _ h => h.2
  obtain ⟨w,k⟩ := (family_pos z (fun θ x hx => by
    simpa only [f,bend_zero] using sq_pos_of_ne_zero (p.det θ x hx))).exists
  exact ⟨w,fun t ht => ⟨p.bent q t,fun θ x hx =>
    sq_pos_iff.mp (k t ht (per_map (p.bent q t).smooth.toPerT (fun a => a.det^2)) θ x hx)⟩⟩

theorem normal_shift (x : KV 4) (s : K) : conormal (x+ktx s 0) = conormal x := by
  rw [conormal,conormal,
    show space (x+ktx s 0) = space x from ksp_add_time x s]

theorem space_ne (l : 0 < R) (hx : x ∈ shell R r) : space x ≠ 0 := by
  intro e
  have k := l.trans_le hx.1
  simp [e] at k

theorem bending_time (p : Anchor R 1 g) (q : Layer R 1 h) (l : R ≤ 1)
    (a : timelike R g) :
    ∀ᶠ t in nhdsZ 0, timelike R (bend g h t) := by
  by_cases r : 0 < R
  · have m := shell_sub (R := R) le_rfl l
    let f (t θ x) := conormal x ⬝ᵥ ((bend g h t θ x)⁻¹ *ᵥ conormal x)
    have z : Pack f {0} (plate R R) := by
      zpatch [(p.mono m).patch,(q.mono m).patch] unfolding [f]
      · exact fun _ hy => space_ne r hy.2.2
      · exact fun _ hy => hy.2
      · rintro ⟨t,θ,x⟩ ⟨rfl : t = 0,_,hx⟩
        simpa using p.det θ x (m hx)
    obtain ⟨w,k⟩ := (family_pos z
      (fun θ x hx => by simpa [f] using a r θ x hx)).exists
    refine ⟨w,fun t ht _ => k t ht (perT_of_step ?_)⟩
    intro _ _ n θ x hx
    unfold f
    rw [normal_shift, (p.bent q t).smooth.step n θ x (m hx)]
  · exact .of_forall fun _ hr => (r hr).elim

theorem bend_fit [LinearTheory] (pg : FitG σ R g) (ph : FitH σ R h) :
    ∀ᶠ t in nhdsZ 0, FitG σ R (bend g h t) := by
  filter_upwards [pg.anchor.bending ph.layer,
    bending_time pg.anchor ph.layer pg.radii.2.le pg.timelike] with t a b
  exact pg.add_var (ph.smul t) a.det b

theorem radial_bend (p : radial g u) (q : radialVar h u) (t) :
    radial (bend g h t) u :=
  Brush.radial_add_var p (Brush.radialVar_smul q t)

/-! ## Wall signals -/

theorem radial_wall (pg : FitG σ R g) (θ t) (v : KS2) :
    FG.Radial (g θ) (ktx t v.1) :=
  let ⟨_,a,x⟩ := pg.radial
  x θ _ (shell_wall a.2.le t v)

theorem coef0_det (pg : FitG σ R g) (θ y) :
    (coef 0 g θ y).det ≠ 0 := by
  rw [coef, FG.coef_zero, (radial_wall pg θ y.1 y.2).det_wall y.2.property]
  exact pg.det _ _ (shell_wall pg.radii.2.le _ _)

theorem face_det (pg : FitG σ R g) (θ y) :
    (dDrive σ g θ y).det ≠ 0 := by
  have e := inv_ne_zero (Brush.unit_wCo pg.pos y.2).ne_zero
  simp only [dDrive,inert,Matrix.det_mul,Matrix.det_transpose,Matrix.det_nonsing_inv,
    Ring.inverse_eq_inv]
  exact mul_ne_zero (mul_ne_zero e (coef0_det pg _ _)) e

def Reflection (d : Phase) (s : K) : Prop :=
  Lap d s ∨ (d = Phase.deck ∧ s = K.pi)

/-- Smooth equivariant wall data before projecting. -/
structure Lens (f : WallTen) : Prop where
  patch : PatchZ (Function.uncurry f) Set.univ
  step {d : Phase} {s : K} : Reflection d s → StepW f d s
  invt : InvtW f

theorem Lens.smooth {f} (h : Lens f) : SmoothW f :=
  smoothW (perW_of_step (fun _ _ l => h.step (.inl l))) h.patch

theorem Lens.signal {f} (h : Lens f) (a : ATFW f) (o : OddW f) :
    SignalW f :=
  ⟨h.smooth,a,o,h.step (.inr ⟨rfl,rfl⟩),h.invt⟩

theorem wCo_neg (σ) (v : KS2) : wCo σ (-v) = wCo σ v := by
  simp [wCo, Collar.wtilt]
  rw [show (-v).1 = -v.1 by rfl, smul_neg,
    show Collar.spin σ.Ω (-v.1) = - Collar.spin σ.Ω v.1 from by
      ext
      simp [Collar.spin]
      split_ifs <;> ring,
    neg_sub_neg, ← neg_sub (σ.d0 • v.1), Matrix.vecMulVec_neg,
    Matrix.neg_vecMulVec, neg_neg]

theorem aisle_reflect (l : 0 ≤ R) (m : R < r)
    (p : SmoothT h (shell R r)) (deck : DeckT h (shell R r))
    (i : Reflection d s) :
    ∀ᶠ w in atTop, StepT h (aisle w R r) d s := by
  have k : StepT h (shell R r) d s := by
    rcases i with i | ⟨rfl,rfl⟩
    · exact p.step i
    · exact deckT_step.mp deck
  filter_upwards [eventually_shellWidth l m, p.eventually_regular] with _ a b
  exact k.thick a b

theorem lens_coef (l : 0 ≤ R) (m : R < 1)
    (p : SmoothT h (shell R 1)) (deck : DeckT h (shell R 1))
    (inv : InvtT h (shell R 1)) (n) :
    Lens (coef n h) where
  patch := by
    zpatch [p.patchZ]
    exact fun _ _ => ⟨trivial,shell_wall m.le _ _⟩
  step i :=
    let ⟨_,k⟩ := (aisle_reflect l m p deck i).exists
    k.coef m.le n
  invt := Brush.coef_invt l m p inv n

theorem lens_frame (p : 0 < 1 + σ.d0) {f} (k : Lens f) : Lens (inert σ f) where
  patch := by
    zpatch [k.patch]
    exact fun _ _ => p
  step i θ t v := by simp only [inert,k.step i θ t v]
  invt θ t v := by simp only [inert,k.invt θ t v,wCo_neg]

theorem byG (p : FitG σ R g) (n) : Lens (inert σ (coef n g)) :=
  lens_frame p.pos (lens_coef p.radii.1 p.radii.2 p.toSmoothT p.deck p.invt n)

theorem byH (p : FitH σ R h) (n) : Lens (inert σ (coef n h)) :=
  lens_frame p.pos (lens_coef p.radii.1 p.radii.2 p.toSmoothT p.deck p.invt n)

theorem dDrive_signal (p : FitH σ R h) : SignalW (dDrive σ h) :=
  (byH p 0).signal p.atf p.odd

-- drive = dDrive difference from bgT

theorem drive_signal [LinearTheory] (p : FitG σ R g) : SignalW (drive σ g) := by
  have q := bg_fit p.pos p.radii.1 p.radii.2
  simpa only [← drive_sub, bg_drive p.pos, sub_zero] using dDrive_signal (p.sub q)

def panel (σ : Speed) (g : LabTen) : WallTen :=
  fun θ x => wallDensity (dDrive σ g θ x) (inert σ (coef 3 g) θ x)

def dPanel (σ : Speed) (g h : LabTen) : WallTen :=
  fun θ x => dWallDensity (dDrive σ g θ x) (inert σ (coef 3 g) θ x)
    (dDrive σ h θ x) (inert σ (coef 3 h) θ x)

theorem lens_panel (p : FitG σ R g) : Lens (panel σ g) where
  patch := by
    have a : Lens (dDrive σ g) := byG p 0
    zpatch [a.patch,(byG p 3).patch] unfolding [panel]
    exact fun _ _ => face_det p _ _
  step i θ t v := by
    simp only [panel, dDrive, (byG p 0).step i θ t v, (byG p 3).step i θ t v]
  invt θ t v := by simp only [panel,dDrive,(byG p 0).invt θ t v,(byG p 3).invt θ t v]

theorem lens_dPanel (p : FitG σ R g) (q : FitH σ R h) : Lens (dPanel σ g h) where
  patch := by
    have a : Lens (dDrive σ g) := byG p 0
    have b : Lens (dDrive σ h) := byH q 0
    zpatch [a.patch,(byG p 3).patch,b.patch,(byH q 3).patch] unfolding [dPanel]
    exact fun _ _ => face_det p _ _
  step i θ t v := by
    simp only [dPanel,dDrive,(byG p 0).step i θ t v,(byG p 3).step i θ t v,
      (byH q 0).step i θ t v, (byH q 3).step i θ t v]
  invt θ t v := by
    simp only [dPanel,dDrive,(byG p 0).invt θ t v,(byG p 3).invt θ t v,
      (byH q 0).invt θ t v,(byH q 3).invt θ t v]

def angular (f : WallTen) : WallTen := fun θ x => atf x.2.1 (f θ x)
def project (f : WallTen) := oddW (angular f)

theorem atf_neg_dir (v : KV 3) (a : KMat 3 3) : atf (-v) a = atf v a := by
  simp only [atf, show (algebraMap K K) = RingHom.id _ by rfl]
  have e : ATF.tang (-v) = ATF.tang v := by
    simp [ATF.tang, Matrix.vecMulVec_neg, Matrix.neg_vecMulVec]
  simp only [show RingHom.id K ∘ (-v) = -v by rfl, e]; rfl

variable {f bSig : WallTen}

theorem Lens.angle (k : Lens f) : Lens (angular f) where
  patch := by zpatch [k.patch] unfolding [angular]
  step i θ t v := by simp only [angular,k.step i θ t v]
  invt θ t v := by
    simp only [angular,k.invt θ t v,show (-v).1 = -v.1 by rfl]
    exact atf_neg_dir ..

theorem Lens.odd (k : Lens f) : Lens (oddW f) where
  patch := by zpatch [k.patch] unfolding [oddW]
  step {d s} i θ t v := by
    simp only [oddW,add_right_comm t s K.pi,k.step i θ t v,k.step i θ (t+K.pi) v]
  invt θ t v := by simp only [oddW,k.invt θ t v,k.invt θ (t+K.pi) v]

theorem atf_bridge (v : KV 3) (a : KMat 3 3) :
    (a.IsSymm ∧ a *ᵥ v = 0 ∧ a.trace = 0) ↔ IsATF v a :=
  ⟨fun ⟨p,q,r⟩ => ⟨⟨p,r⟩,q⟩,fun ⟨⟨p,r⟩,q⟩ => ⟨p,q,r⟩⟩

theorem angular_atf : ATFW (angular f) :=
  fun _ x => (atf_bridge ..).mpr (isATF_atf x.2.property _)

theorem odd_atf (p : ATFW f) : ATFW (oddW f) :=
  Brush.atf_smul (Brush.atf_sub (b := fun θ x => f θ (x.1+K.pi,x.2))
    p (fun _ _ => p _ _)) _

theorem is_odd (p : PerW f) : OddW (oddW f) := by
  intro θ t v
  have eq := p.time θ t v 1 .one
  rw [mul_one,two_mul,←add_assoc] at eq
  simp only [oddW,eq,←smul_neg,neg_sub]

theorem Lens.projection (p : Lens f) : SignalW (project f) :=
  p.angle.odd.signal (odd_atf angular_atf) (is_odd p.angle.smooth.toPerW)

theorem mom_signal (p : FitG σ R g) : SignalW (mom σ g) :=
  (lens_panel p).projection

theorem dmom_signal (p : FitG σ R g) (q : FitH σ R h) : SignalW (dmom σ g h) :=
  (lens_dPanel p q).projection

theorem pair_atf {v : KV 3} {a : KMat 3 3} (p : IsATF v a) (b) :
    EE.pair (atf v b) a = EE.pair b a := by
  rw [EE.pair_comm,EE.pair_comm b,EE.pair_eq_trace,EE.pair_eq_trace,p.1.transpose,
    p.trace_mul_atf]

theorem angular_pair (p : ATFW bSig) : pairW (angular f) bSig = pairW f bSig := by
  rw [pairW_eq,pairW_eq]
  refine congrArg wholeW ?_
  exact funext fun θ => funext fun x => pair_atf ((atf_bridge ..).mp (p θ x)) _

theorem odd_pair (p : SmoothW f) (q : SignalW bSig) :
    pairW (oddW f) bSig = pairW f bSig := by
  let F : WField K := fun θ x => EE.pair (f θ x) (bSig θ x)
  have t := whole_time (f := F) (by
    zpatch [p.patchZ,q.patchZ] unfolding [F,EE.pair])
    (fun θ t v => by
      unfold F
      rw [← mul_one (2*K.pi),p.time _ _ _ 1 .one,q.time _ _ _ 1 .one]) K.pi
  have e : (fun θ x => EE.pair (oddW f θ x) (bSig θ x)) =
      fun θ x => (2:K)⁻¹ * (F θ x + F θ (x.1+K.pi,x.2)) := by
    funext θ x
    obtain ⟨t,v⟩ := x
    simp only [oddW,F,q.odd θ t v,pair_scale_l]
    simp [EE.pair,add_mul,Finset.sum_add_distrib,sub_eq_add_neg]
  rw [pairW_eq,pairW_eq,e,wholeW_scale,wholeW_add,t,← two_mul,inv_mul_cancel_left₀ (by norm_num)]

theorem project_pair (p : Lens f) (q : SignalW bSig) :
    pairW (project f) bSig = pairW f bSig := by
  rw [project,odd_pair p.angle.smooth q,angular_pair q.atf]

/-! ## Regular paths on a shell -/

/-- Family with instantaneous velocity 'h'. For some thickening, joint
patch at t and symmetry + periods on the thickening, uniformly near t. -/
structure Stroke (R r : K) (k : K → LabTen) (t : K) (h : LabTen) : Prop where
  pages : ∀ᶠ w in atTop, (Pack k {t} (floorT w R r)) ∧
    (∀ θ x, x ∈ aisle w R r → HasDifZ (fun s => k s θ x) t 1 (h θ x)) ∧
    ∀ᶠ s in nhdsZ t, PerT (k s) (aisle w R r) ∧
      ∀ θ x, x ∈ aisle w R r → (k s θ x).IsSymm

variable {k : K → LabTen} {t : K}

namespace Stroke

theorem mono (p : Stroke R r k t h) {a b} (m : shell a b ⊆ shell R r) :
    Stroke a b k t h := by
  constructor
  refine p.pages.mono ?_
  rintro w ⟨z,d,f⟩
  have e : aisle w a b ⊆ aisle w R r := kThick_mono m
  exact ⟨z.mono (Set.prod_mono .rfl (Set.prod_mono .rfl e)),fun _ _ hx => d _ _ (e hx),
    f.mono fun _ c => ⟨c.1.mono e,fun _ _ hx => c.2 _ _ (e hx)⟩⟩

theorem patch (p : Stroke R r k t h) : Pack k {t} (plate R r) :=
  let ⟨_,q⟩ := p.pages.exists
  q.1.mono (Set.prod_mono .rfl (Set.prod_mono .rfl subset_kThick))

theorem speed (p : Stroke R r k t h) (θ) (hx : x ∈ shell R r) :
    HasDifZ (fun s => k s θ x) t 1 (h θ x) :=
  let ⟨_,q⟩ := p.pages.exists
  q.2.1 θ x (page_mem hx)

theorem base (p : Stroke R r k t h) : Layer R r (k t) := by
  constructor
  refine p.pages.mono ?_
  rintro w ⟨z,_,f⟩
  obtain ⟨a,b⟩ := of_eventually_nhdsZ f
  exact ⟨a,z.right (fun _ hx => ⟨rfl,hx⟩),b⟩

theorem _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.HasDifZ.kentry {m n : ℕ} {f : K → KMat m n} {a : KMat m n} {b}
    (d : HasDifZ f t b a) (i j) : HasDifZ (fun s => f s i j) t b (a i j) :=
  (HasDifZ.apply (f := fun s i j => f s i j) d i).apply j

theorem velocity (p : Stroke R r k t h) : Layer R r h := by
  constructor
  refine p.pages.mono ?_
  rintro w ⟨z,d,f⟩
  refine ⟨perT_of_step ?_, ?_, ?_⟩
  · intro _ s l θ x hx
    refine (d _ _ (thick_move s hx)).uniq ((d θ _ hx).congr ?_)
    exact f.mono fun _ a => (a.1.step l θ x hx).symm
  · have vel : PatchZ (fun p => difZ (fun s => k s p.1 p.2) t 1) (floorT w R r) := by
      zpatch [z]
      exact fun _ hx => ⟨rfl,hx⟩
    refine vel.congr (r := w) ?_
    rintro p ⟨q,⟨-,y,hy,e⟩,m⟩
    exact (d _ _ ⟨y,hy,kBall_trans (mem_kBall_prod.mp m).2 e⟩).difZ
  · intro θ x hx
    ext i j
    refine ((d θ x hx).kentry j i).uniq (((d θ x hx).kentry i j).congr ?_)
    exact f.mono fun _ a => (a.2 θ x hx).apply j i

theorem stamp_speed (p : Stroke R r k t h) (ν θ) (hx : x ∈ shell R r) :
    ∀ᶠ y in nhdsZ x,
      HasDifZ (fun s => stamp ν (k s) θ y) t 1 (stamp ν h θ y) :=
  let ⟨_,q⟩ := p.pages.exists
  mem_of_superset (page_near hx) (fun _ hy => q.2.1 _ _ hy)

theorem speed_near (p : Stroke R r k t h) (θ) (hx : x ∈ shell R r) :
    ∀ᶠ y in nhdsZ x, HasDifZ (fun s => k s θ y) t 1 (h θ y) := by
  simpa only [stamp_zero_phase] using p.stamp_speed 0 θ hx

end Stroke

theorem Layer.stroke_bend (p : Layer R r g) (q : Layer R r h) (t) :
    Stroke R r (bend g h) t h := by
  constructor
  filter_upwards [p.pages,q.pages] with w a b
  refine ⟨?_,fun θ x hx => ?_,.of_forall (fun s => ⟨perT_of_step ?_,?_⟩)⟩
  · zpatch [a.patch,b.patch]
    exact fun _ hx => hx.2
  · simpa using! (HasDifZ.const (g θ x)).add
      ((HasDifZ.id (x := t) (v := 1)).smul (.const (h θ x)))
  · exact fun _ _ l _ _ hx => congrArg₂ (fun x y => x + s • y)
      (a.step l _ _ hx) (b.step l _ _ hx)
  · exact fun _ _ hx => (a.symm _ _ hx).add ((b.symm _ _ hx).smul s)

theorem Layer.stroke_still (p : Layer R r g) (t) :
    Stroke R r (fun _ => g) t 0 := by
  constructor
  filter_upwards [p.pages] with w a
  refine ⟨?_,fun _ _ _ => .const _,.of_forall (fun _ => ⟨a.toPerT,a.symm⟩)⟩
  zpatch [a.patch]
  exact fun _ hx => hx.2

def roam (b : Phase) (g : LabTen) (t : K) : LabTen :=
  fun θ => g (θ+t • b)

@[scoped simp] theorem roam_zero (b g) : roam b g 0 = g := by funext θ; simp [roam]

theorem Layer.roaming (p : Layer R r g) (b) :
    Stroke R r (roam b g) 0 (dPhase b g) := by
  constructor
  filter_upwards [p.pages] with w a
  refine ⟨?_,fun θ x hx => ?_,.of_forall (fun t => ⟨perT_of_step ?_,?_⟩)⟩
  · zpatch [a.patch] unfolding [roam]
    exact fun _ hx => ⟨trivial,hx.2.2⟩
  · exact difPhase (a.patch.left fun _ _ => ⟨trivial,hx⟩) θ b
  · intro d s i θ x hx
    rw [roam,roam,add_right_comm θ,a.step i _ _ hx]
  · exact fun _ _ hx => a.symm _ _ hx

theorem Layer.d_phase (p : Layer R r g) (b) : Layer R r (dPhase b g) :=
  (p.roaming b).velocity

/-! ## Analytic families -/

/-- Separate regularity on a common width; price control. -/
structure Reel (R r : K) (p w a : ℝ) (k : K → LabTen) : Prop where
  width : ShellWidth w R r
  le : p ≤ w
  regular {s : K} : s ∈ disc p 0 → RegularZ w (Function.uncurry (k s)) (plate R r)
  price {s : K} : s ∈ disc p 0 → ∀ θ x, x ∈ shell R r → Price a (k s θ x)
  hol (θ x) (hx : x ∈ shell R r) : Hol (fun s => k s θ x) (disc p 0)
  pages {s : K} : s ∈ disc p 0 → Page w R r (k s)

namespace Reel

variable {p a : ℝ} (hk : Reel R r p w a k)
include hk

theorem thicker_hol (θ : Phase) (hx : x ∈ aisle w R r) :
    Hol (fun s => k s θ x) (disc p 0) := by
  obtain ⟨y,hy,d⟩ := hx
  obtain ⟨_,u⟩ := hk.width.through
  intro z hz m
  exact (u.through y hy).arc_of (f := fun t => k (z t) θ)
    (fun _ ht => holT_right (hk.regular (m ht)) θ _ hy)
    (fun _ hb => hk.hol _ _ hb.2 hz m) _ d

theorem thicker_price (hs : s ∈ disc p 0) (θ : Phase) (hx : x ∈ aisle w R r) :
    Price a (k s θ x) := by
  obtain ⟨y,hy,d⟩ := hx
  obtain ⟨_,u⟩ := hk.width.through
  exact (u.through y hy).price_of (holT_right (hk.regular hs) θ _ hy)
    (fun _ hb => hk.price hs _ _ hb.2) _ d

theorem joint :
    RegularZ w (fun z => k z.1 z.2.1 z.2.2) (disc p 0 ×ˢ plate R r) := by
  have sb (t) (ht : t ∈ disc p (0 : K)) : kBall w t ⊆ disc p 0 :=
    fun _ hx => kBall_trans (kBall_anti hk.le hx) ht
  constructor
  · rw [kThick_prod]
    refine (liftsOn_disc_prod (f := fun s => Function.uncurry (k s))
      ?_ ?_ (fun _ hs => (hk.regular hs).lifts)).mono
        (Set.prod_mono (by rintro _ ⟨_,ht,hx⟩; exact sb _ ht hx) .rfl)
    · rw [thick_plate]
      exact fun _ hx => hk.thicker_hol _ hx.2
    · rw [thick_plate]
      exact fun _ hs => ⟨a,fun _ hx => hk.thicker_price hs _ hx.2⟩
  · intro z hz
    rw [kBall_prod]
    refine hol_prod (fun _ hs => (hk.regular (sb _ hz.1 hs)).hol _ hz.2) ?_
    exact fun y hx => (hk.thicker_hol y.1 ⟨_,hz.2.2,(mem_kBall_prod.mp hx).2⟩).mono
      (sb _ hz.1)

theorem tangent_stroke : Stroke R r k 0 (tangent k) := by
  have D : (0 : K) ∈ disc p 0 := mem_kBall
  constructor
  filter_upwards [eventually_ge_atTop w] with v l
  have Z : Pack k {0} (floorT w R r) := hk.joint.thick.patchZ.mono (by
    rw [kThick_prod, thick_plate]
    exact Set.prod_mono (Set.singleton_subset_iff.mpr (subset_kThick D)) .rfl)
  refine ⟨Z.mono (Set.prod_mono .rfl (Set.prod_mono .rfl (kThick_anti l))),
    fun θ x hx => ?_, ?_⟩
  · exact ((Z.left (a := (θ,x)) (s := {0}) (fun _ h => ⟨h,trivial,kThick_anti l hx⟩)).holAt
      (x := 0) rfl).hasDifZ _
  · exact ⟨p,fun _ hs => ⟨(hk.pages hs).toPerT.mono (kThick_anti l),
      fun _ _ hx => (hk.pages hs).symm _ _ (kThick_anti l hx)⟩⟩

end Reel

theorem stroke_pencil (p : Pencil σ R u k) :
    Stroke R 1 k 0 (tangent k) := by
  have D : (0 : K) ∈ delta := delta_eq_disc.symm ▸ (mem_kBall : (0 : K) ∈ disc 0 0)
  have radii := (p.fit D).radii
  obtain ⟨c,z⟩ := p.width
  obtain ⟨a,m⟩ := p.price
  obtain ⟨w,h,l⟩ := ((eventually_shellWidth radii.1 radii.2).and
    (eventually_ge_atTop c)).exists
  rw [delta_eq_disc] at z m
  refine Reel.tangent_stroke (p := 0) (w := w) (a := a)
    ⟨h,h.nonneg,fun e => (z _ e).weaken l, m _, ?_, ?_⟩
  · rw [← delta_eq_disc]
    exact fun _ _ hx => (p.arc _ _ hx).hol
  · intro s hs
    have pg := p.fit (s := s) (by rwa [delta_eq_disc])
    exact make_page h ((z _ hs).weaken l) pg.toPerT pg.symm

end Wave.Lab.Weigh

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS
