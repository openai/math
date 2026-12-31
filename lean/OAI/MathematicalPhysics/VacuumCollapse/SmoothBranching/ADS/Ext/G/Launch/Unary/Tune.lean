module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Launch.UnaryWeave
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Launch.PencilAperture
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Launch.Spoke
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Pulse.CanvasPolar
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Launch.Capsule.Capsule
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseZPrice

/-!
# Flow and phase on a leg

Reflecting proof (ADS G-end). On the optical cell we integrate along
rays. We need it preserving prices; also the price improvement
if the integrand is supported in a narrow band near the wall.
We set up estimates in the leg algebra, and construct the wave
phase `tune` below.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Launch.Unary

set_option autoImplicit false

@[expose] public section
noncomputable section

section

open ZoomCalc Wave Wave.Pr Screen Filter Garden AxK
open Catalyst (Recipe Boll)
open scoped Matrix
open scoped FastAdd

section
variable [Zoom] {Z : Type} {D : Garden Z} {n : ℕ} {p q : ℝ}

theorem dif_sum {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
    [ArcTheory] {f : X → A} {x} (h : HolAt f x) (v : X) :
    difZ f x v = ∑ i, v i • difZ f x (Pi.single i 1) := by
  let L := h.difZLinear
  change L v = ∑ i, _ • L _
  simp_rw [← map_smul, ← map_sum]
  congr 1; ext j; simp [Finset.sum_apply, Pi.single_apply]

theorem dif_dot [ArcTheory] {f : X → K} {x} (h : HolAt f x) (v : X) :
    difZ f x v = (fun i => difZ f x (Pi.single i 1)) ⬝ᵥ v := by
  rw [dotProduct_comm]; exact dif_sum h v

theorem Garden.Crop.ktx {f : Plant Z K} {g : Plant Z (KV n)}
    (hf : D.Crop p f) (hg : D.Crop p g) :
    D.Crop p (fun z x => ktx (f z x) (g z x)) := by
  apply pi
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp only [ktx_zero]; exact hf
  · simp only [ktx_succ]; exact hg.node _

end
variable [Request] [Design] [Block] [Loom] [Dress] [Beacon] [Lens] [Shade]

-- Internal development towards RibbonTheory: we use a common workspace
-- (including calculus theories) in a group of lemmas.

set_option linter.unusedSectionVars false

variable [StrandTheory] [ArcTheory]

open Screen.Pulse
abbrev leg (σ : Bool) := row σ true
abbrev tag (σ : Bool) := row σ false
abbrev strip := lane Beacon.pilot.width
variable {σ k : Bool} {z : Bobbin} {x : X}

namespace Garden.patch

variable (hx : (row σ k).patch z x)
include hx

theorem volume : Vol z.dial := hx.1

theorem boll : z.recp ∈ Boll := hx.2.1

theorem mem : (z.angle,x) ∈ rect σ k z.dial := hx.2.2

theorem lane : chi x ∈ strip := hx.mem.1

theorem ticket : Price 0 (off σ k z.dial z.angle x) := hx.mem.2

end Garden.patch

variable [Spoke]

theorem pilot_nonneg : 0 ≤ Beacon.pilot.width :=
  le_trans (by price []) Spoke.worthy.width_lo

def route (a : X) (χ : K) : X := pt (a 0) χ (rayUnit a)

namespace Garden.patch

theorem afloat (hx : (row σ k).patch z x) : Afloat (chi x) := lane_afloat pilot_nonneg hx.lane

variable (hx : (tag σ).patch z x)
include hx

theorem path {χ} (hχ : χ ∈ strip) : (tag σ).patch z (route x χ) :=
  ⟨hx.volume, hx.boll, StrandTheory.pack_rect σ false _ (x 0) _ _ _ hx.ticket hχ⟩

theorem return_route : route x (chi x) = x :=
  StrandTheory.pack_off σ false z.dial z.angle _ hx.lane

end Garden.patch

def dialRad (x : X) : X := srad x • dr x

theorem rad_eq (hx : srad x ≠ 0) : dialRad x = ktx 0 (ksp x) := by
  rw [dialRad, dr, ← ktx_smul, mul_zero, smul_inv_smul₀ hx]

theorem root_eq (x : X) : srad x = krad (ksp x) :=
  K.sqrt_eq (krad_nonneg _) (krad_sq _)

theorem range_eq (x : X) : rho (chi x) = 2 * srad x := by rw [root_eq]; exact rho_angle _

theorem Garden.patch.pos (hx : (row σ k).patch z x) : 0 < srad x :=
  pos_of_mul_pos_right (range_eq x ▸ hx.afloat.rho_pos) (by norm_num)

variable [ElemTheory] [IntegrationTheory]

private theorem arc_route (hx : (tag σ).patch z x) {χ} (hχ : χ ∈ strip) :
    ∃ c : K, HasDifZ (route x) χ 1 (c • dialRad (route x χ)) := by
  let v := ktx 0 ((2:K)⁻¹ • (rayUnit x).1)
  have e : route x = fun y => ktx (x 0) 0 + rho y • v := by
    funext y; unfold v; rw [← ktx_smul, ← ktx_add, mul_zero, add_zero, zero_add,
      smul_smul, ← div_eq_mul_inv]; rfl
  have u : dialRad (route x χ) = rho χ • v := by
    rw [rad_eq (hx.path hχ).pos.ne']; unfold route pt v
    rw [ksp_ktx, ← ktx_smul, mul_zero, smul_smul, ← div_eq_mul_inv]
  let a := lane_afloat pilot_nonneg hχ
  refine ⟨(1 * (1 + (rho χ / 2)^2)) / rho χ, ?_⟩
  rw [u, smul_smul, div_mul_cancel₀ _ a.rho_pos.ne', e]
  have h := (HasDifZ.const (ktx (x 0) 0)).add
    ((hasDifZ_rho a.sector 1).linear (LinearMap.toSpanSingleton K X v))
  rw [zero_add] at h
  exact h

variable {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
variable {R : Type} [Reps A R] [AddCommGroup R] [Module ℝ R] [RepsCart A R]

/-- Lift jointly at fixed dial with auxiliary parameters. -/
theorem Garden.Rich.liftAt {Y R' : Type} [Reps Y R'] {U : Set Y} {f : Plant Bobbin A}
    (hf : (row σ k).Rich f) {b : Y → Bobbin} {ξ}
    (hv : Vol ξ) (he : ∀ y ∈ U, (b y).dial = ξ)
    (hr : LiftsOn (fun y => (b y).recp) U) (ha : LiftsOn (fun y => (b y).angle) U)
    {g : Y → X} (hg : LiftsOn g U) (hm : ∀ y ∈ U, (row σ k).patch (b y) (g y)) :
    LiftsOn (fun y => f (b y) (g y)) U := by
  have h := LiftsOn.coord_iff.mpr ((show Sew σ k (unwind f) from hf).lifts hv)
  refine (h.comp (hr.pair (ha.pair hg)) (fun y hy => ?_)).congr (fun y hy => ?_)
  · exact ⟨(hm y hy).boll, he y hy ▸ (hm y hy).mem⟩
  · rw [← he y hy]

/-! ## Label integral -/

def integrand (f : Plant Bobbin A) (z : Bobbin) (x : X) (χ : K) : A :=
  (K.sin χ)⁻¹ • f z (route x χ)

def roll (f : Plant Bobbin A) : Plant Bobbin A :=
  fun z x => ∫ᶻ χ in wallAngle..chi x, integrand f z x χ

theorem segment {a} (ha : a ∈ strip) : (boxZ wallAngle a).set ⊆ strip := by
  rw [boxZ_set_k]
  exact (lane_ord pilot_nonneg).uIcc_subset (lane_wall pilot_nonneg) ha

variable {Y R' : Type} [Reps Y R'] {U : Set Y} {f : Plant Bobbin A}

private theorem lifts_route {g : Y → X} (hg : LiftsOn g U)
    (hm : ∀ y ∈ U, 0 < srad (g y))
    {χ} (hc : LiftsOn χ U) (hi : ∀ y ∈ U, χ y ∈ strip) :
    LiftsOn (fun y => route (g y) (χ y)) U := by
  have hd := lifts_dirAt.comp hg (fun y hy => krad_pos_iff.mp (root_eq _ ▸ hm y hy))
  exact lifts_pt.comp ((hg.apply 0).pair (hc.pair hd)) (fun y hy =>
    ⟨trivial, (lane_afloat pilot_nonneg (hi y hy)).sector, trivial⟩)

private theorem integrand_lifts (hf : (tag σ).Rich f) {b : Y → Bobbin} {ξ}
    (hv : Vol ξ) (he : ∀ y ∈ U, (b y).dial = ξ)
    (hr : LiftsOn (fun y => (b y).recp) U) (ha : LiftsOn (fun y => (b y).angle) U)
    {g : Y → X} (hg : LiftsOn g U) (hm : ∀ y ∈ U, (tag σ).patch (b y) (g y))
    {χ} (hc : LiftsOn χ U) (hi : ∀ y ∈ U, χ y ∈ strip) :
    LiftsOn (fun y => integrand f (b y) (g y) (χ y)) U := by
  have h := fun y hy => lane_afloat pilot_nonneg (hi y hy)
  refine (hc.sin.inv fun y hy => (h y hy).sin_pos.ne').smul
    (hf.liftAt hv he hr ha ?_ fun y hy => (hm y hy).path (hi y hy))
  exact lifts_route hg (fun y hy => (hm y hy).pos) hc hi

private theorem integrand_one (hf : (tag σ).Rich f) (hx : (tag σ).patch z x) :
    LiftsOn (integrand f z x) (boxZ wallAngle (chi x)).set :=
  integrand_lifts hf hx.volume (b:=fun _ => z) (fun _ _ => rfl) (.const _) (.const _) (.const _)
    (fun _ _ => hx) .id (fun _ hy => segment hx.lane hy)

include R in
theorem Garden.Crop.roll {p} (hf : (tag σ).Crop p f) : (tag σ).Crop p (roll f) := by
  have hs := stitch hf
  have c : Cost σ false p (unwind (Unary.roll f)) := by
    intro ξ hξ R hR θ x hx
    exact (hs.strung hR).primitive_price (fun _ hv => hs.cost _ hv _ hR) _ hξ _ _ hx
  refine ⟨?_, fun hx => c _ hx.volume _ hx.boll _ _ hx.mem⟩
  refine ⟨⟨p,c⟩, ?_, ?_, fun hR => (hs.strung hR).primitive⟩
  · intro ξ hv
    apply LiftsOn.coord_iff.mp
    refine liftsOn_boxZ (.const _) (lifts_angleAt.comp LiftsOn.id.snd.snd (fun _ _ => trivial))
      (integrand_lifts hf.rich hv (fun _ _ => rfl) LiftsOn.id.fst.fst LiftsOn.id.fst.snd.fst
        LiftsOn.id.fst.snd.snd (fun _ hw => ⟨hv,hw.1⟩) LiftsOn.id.snd
        (fun _ hw => segment hw.1.2.1 hw.2))
  · intro ξ hv R hR θ x hx T hT hD
    refine arc_integralZ_finite (fun χ hχ => (Arc.const _).smul
      ((hs.hol hv hR ?_).arc hT hD)) (fun _ ht =>
        integrand_one hf.rich ⟨hv, Recipe.disc_subset hR (hD ht), hx⟩)
    have p : (tag σ).patch ⟨ξ,R,θ⟩ x := ⟨hv,hR,hx⟩
    exact (p.path (segment p.lane hχ)).mem

theorem dif_roll (hf : (tag σ).Rich f) (hx : (tag σ).patch z x) :
    difZ (roll f z) x (dialRad x) = f z x :=
  (Sew.strung hf hx.boll).primitive_euler hx.volume hx.mem

theorem chi_route (a : X) {χ} (hχ : χ ∈ strip) : chi (route a χ) = χ := by
  have h := lane_afloat pilot_nonneg hχ
  exact angleAt_pt _ _ h.sector h.pos

variable [GenericTheory]

include R in
theorem roll_wall (hf : (tag σ).Rich f) (hx : (tag σ).patch z x) (he : chi x = wallAngle) :
    roll f z x = 0 :=
  integralZ_eq_zero_of_mass_zero (by rw [boxZ_mass_k, he, sub_self]) (integrand_one hf hx)

include R in
private theorem short_integral {p q} {g : K → A} {a c : K}
    (hg : LiftsOn g (Set.uIcc a c))
    (hp : ∀ t ∈ Set.uIcc a c, Price p (g t))
    (hs : ∀ t ∈ Set.uIcc a c, g t ≠ 0 → High q (t - a)) :
    Price (q+p) (∫ᶻ t in a..c, g t) := by
  have hi {b} (hb : b ∈ Set.uIcc a c) (hq : Price q (b-a)) :
      Price (q+p) (∫ᶻ t in a..b, g t) := by
    have sub : (boxZ a b).set ⊆ Set.uIcc a c :=
      boxZ_set_k a b ▸ Set.uIcc_subset_uIcc_left hb
    exact price_integralZ_finite (boxZ_mass_k a b ▸ hq) (hg.mono sub) fun _ ht => hp _ (sub ht)
  let d := mon q
  have hd : ExactPrice q d := .mon _
  by_cases w : |c-a| ≤ |d|
  · exact hi Set.right_mem_uIcc (hd.price.of_abs_le w)
  obtain ⟨b,hb,he⟩ : ∃ b ∈ Set.uIcc a c, |b-a| = |d| := by
    rw [not_le, lt_abs] at w
    rcases w with w | w
    · exact ⟨a + |d|, Set.mem_uIcc.mpr (.inl ⟨le_add_of_nonneg_right (abs_nonneg _), (le_sub_iff_add_le').mp w.le⟩), by simp⟩
    · rw [neg_sub] at w
      exact ⟨a - |d|, Set.mem_uIcc.mpr (.inr ⟨le_sub_comm.mp w.le,
        sub_le_self _ (abs_nonneg _)⟩), by simp⟩
  have s := Set.uIcc_subset_uIcc_right hb
  have hz : (∫ᶻ t in b..c, g t) = 0 := by
    rw [← integralZ_zero (boxZ b c)]
    refine integralZ_congr ?_
    rw [boxZ_set_k]
    intro t ht
    by_contra ht'
    have e := (hs t (s ht) ht').abs_lt hd.low
    rw [← he] at e
    apply e.not_ge
    rcases Set.mem_uIcc.mp hb with ⟨l,r⟩|⟨r,l⟩
    · rw [Set.uIcc_of_le r] at ht
      rw [abs_of_nonneg (sub_nonneg.mpr l)]
      exact le_trans (sub_le_sub_right ht.1 _) (le_abs_self _)
    · rw [Set.uIcc_of_ge r] at ht
      rw [abs_of_nonpos (sub_nonpos.mpr l)]
      exact le_trans (neg_le_neg (sub_le_sub_right ht.2 _)) (neg_le_abs _)
  rw [← boxZ_add_k (hg.mono (Set.union_subset (Set.uIcc_subset_uIcc_left hb) s)), hz, add_zero]
  exact hi hb (hd.price.of_abs_le he.le)

include R in
theorem roll_band {p q} (hq : 0 ≤ q) (hf : (tag σ).Crop p f)
    (hs : ∀ {z x}, (tag σ).patch z x → f z x ≠ 0 → High q (chi x - wallAngle)) :
    (tag σ).Crop (q+p) (roll f) := by
  refine ⟨hf.roll.rich, fun {z x} hx => ?_⟩
  have sub : Set.uIcc wallAngle (chi x) ⊆ strip := boxZ_set_k _ _ ▸ segment hx.lane
  have h χ (hc : χ ∈ Set.uIcc wallAngle (chi x)) (hi : integrand f z x χ ≠ 0) : High q (χ - wallAngle) := by
    rw [← chi_route x (sub hc)]
    exact hs (hx.path (sub hc)) (fun he => hi (by rw [integrand, he, smul_zero]))
  apply short_integral (boxZ_set_k _ _ ▸ integrand_one hf.rich hx) _ h
  intro χ hc
  by_cases hi : integrand f z x χ = 0
  · rw [hi]; exact .zero
  have hp := (h χ hc hi).mono hq
  have hm : ExactPrice 0 (K.sin χ) := by
    obtain ⟨a,ha,hp⟩ := hp
    have hh := hp.sin_sub
    rw [show K.sin wallAngle = 1 from K.sin_pi_div_two] at hh
    simpa only [add_sub_cancel] using ExactPrice.one.add (hh.high ha)
  simpa only [neg_zero, zero_add, integrand] using hm.inv.price.smul (hf.price (hx.path (sub hc)))

include R in
theorem wall_unique (hf : (tag σ).Rich f)
    (hf0 : ∀ {z x}, (tag σ).patch z x → chi x = wallAngle → f z x = 0)
    (hd : ∀ {z x}, (tag σ).patch z x → difZ (f z) x (dialRad x) = 0)
    (hx : (tag σ).patch z x) : f z x = 0 := by
  have s : Set.uIcc wallAngle (chi x) ⊆ strip := boxZ_set_k _ _ ▸ segment hx.lane
  have h : LiftsOn (fun χ => f z (route x χ)) (Set.uIcc wallAngle (chi x)) :=
    hf.liftAt hx.volume (b:=fun _ => z) (fun _ _ => rfl) (.const _) (.const _)
      (lifts_route (.const _) (fun _ _ => hx.pos) .id (fun _ ht => s ht))
      fun _ ht => hx.path (s ht)
  have w := s Set.left_mem_uIcc
  calc
    _ = f z (route x (chi x)) := by rw [hx.return_route]
    _ = f z (route x wallAngle) := eq_of_hasDifZ_zero h (fun χ hχ => by
      have hs := s (Set.uIoo_subset_uIcc_self hχ)
      obtain ⟨c,hc⟩ := arc_route hx hs
      have hl := hf.holAt (hx.path hs)
      have hr := hc.comp hl
      rwa [hl.difZ_dir_smul, hd (hx.path hs), smul_zero] at hr)
    _ = 0 := hf0 (hx.path w) (chi_route x w)

/-! ## Event integral -/

variable [Wire] [WireOK]

/-- Change from label to event or vice versa. -/
def spin (σ k : Bool) : Plant Bobbin X :=
  fun z => Wire.change σ k z.dial z.angle

abbrev rise (σ : Bool) := spin σ false
abbrev readout (σ : Bool) := spin σ true

namespace Garden.patch

variable (hx : (row σ k).patch z x)
include hx

theorem iris : Aperture σ z.dial z.angle := WireOK.leg _ _ _ hx.volume

theorem spun : (row σ (!k)).patch z (spin σ k z x) :=
  ⟨hx.volume, hx.boll, hx.iris.maps hx.mem⟩

theorem twice : spin σ (!k) z (spin σ k z x) = x := hx.iris.inverse hx.mem

theorem rot_radius : srad (spin σ k z x) = srad x := hx.iris.rad hx.mem

theorem rot_angle : chi (spin σ k z x) = chi x := by
  simp only [chi, ← root_eq, hx.rot_radius]

end Garden.patch

theorem spin_rich : (row σ k).Rich (spin σ k) :=
  Sew.of_strung (WireOK.pull _ _ _ Strung.event)

theorem Garden.Rich.pull (k : Bool) (hf : (row σ (!k)).Rich f) :
    (row σ k).Rich (fun z x => f z (spin σ k z x)) := by
  change Sew _ _ _ at hf
  refine ⟨?_, ?_, ?_, fun hR => WireOK.pull _ _ _ (hf.strung hR)⟩
  · obtain ⟨p,hp⟩ := hf.bound
    exact ⟨p, fun ξ hv R hR θ x hx => hp _ hv _ hR _ _ ((WireOK.leg σ ξ θ hv).maps hx)⟩
  · intro ξ hv i
    apply (hf.lifts hv i).comp (.pair LiftsOn.id.fst (.pair LiftsOn.id.snd.fst
      (LiftsOn.coord_iff.mpr (Sew.lifts (spin_rich (σ:=σ) (k:=k)) hv)))) _
    intro w hw
    exact ⟨hw.1, (WireOK.leg _ _ _ hv).maps hw.2⟩
  · intro ξ hv R hR θ x hx
    exact hf.hol hv hR ((WireOK.leg _ _ _ hv).maps hx)

theorem Garden.Crop.pull (k : Bool) {p} (hf : (Unary.row σ (!k)).Crop p f) :
    (Unary.row σ k).Crop p (fun z x => f z (spin σ k z x)) :=
  ⟨hf.rich.pull k, fun hx => hf.price hx.spun⟩

/-- Euler vector, pushed forward from the label chart. -/
def drive (σ : Bool) : Plant Bobbin X :=
  fun z x => difZ (rise σ z) (readout σ z x) (dialRad (readout σ z x))

/-- Euler derivative. -/
def rollD (σ : Bool) (f : Plant Bobbin A) : Plant Bobbin A :=
  fun z x => difZ (f z) x (drive σ z x)

theorem spin_dif_inv (hx : (row σ k).patch z x) (v : X) :
    difZ (spin σ (!k) z) (spin σ k z x) (difZ (spin σ k z) x v) = v := by
  rw [← (spin_rich.holAt hx.spun).difZ_comp (spin_rich.holAt hx)]
  exact (HasDifZ.id.congr ((patch_near hx).mono fun _ hy => hy.twice.symm)).difZ

theorem rollD_rise (hf : (leg σ).Rich f) (hx : (tag σ).patch z x) :
    rollD σ f z (rise σ z x) =
      difZ (fun y => f z (rise σ z y)) x (dialRad x) := by
  rw [rollD, drive, show readout σ z (rise σ z x) = x from hx.twice]
  exact ((hf.holAt hx.spun).difZ_comp (spin_rich.holAt hx) (dialRad x)).symm

theorem dir_drive (hx : (leg σ).patch z x) :
    difZ (readout σ z) x (drive σ z x) = dialRad (readout σ z x) := by
  have h := spin_dif_inv hx.spun (dialRad (readout σ z x))
  rw [hx.twice] at h; exact h

theorem rollD_read (hf : (tag σ).Rich f) (hx : (leg σ).patch z x) :
    rollD σ (fun z y => f z (readout σ z y)) z x =
      difZ (f z) (readout σ z x) (dialRad (readout σ z x)) := by
  rw [← dir_drive hx]
  exact (hf.holAt hx.spun).difZ_comp (spin_rich.holAt hx) _

def flow (σ : Bool) (f : Plant Bobbin A) : Plant Bobbin A :=
  fun z x => roll (fun z y => f z (rise σ z y)) z (readout σ z x)

include R in
theorem Garden.Crop.flow {p} (hf : (leg σ).Crop p f) :
    (leg σ).Crop p (flow σ f) :=
  (hf.pull false).roll.pull true

include R in
theorem flow_band {p q} (hq : 0 ≤ q) (hf : (leg σ).Crop p f)
    (hs : ∀ {z x}, (leg σ).patch z x → f z x ≠ 0 → High q (chi x - wallAngle)) :
    (leg σ).Crop (q+p) (flow σ f) :=
  (roll_band hq (hf.pull false) (fun hx he =>
    hx.rot_angle ▸ hs hx.spun he)).pull true

include R in
theorem flow_wall (hf : (leg σ).Rich f) (hx : (leg σ).patch z x) (he : chi x = wallAngle) :
    flow σ f z x = 0 :=
  roll_wall (hf.pull false) hx.spun (hx.rot_angle.trans he)

include R in
theorem flow_euler {p} (hf : (leg σ).Crop p f) (hx : (leg σ).patch z x) :
    rollD σ (flow σ f) z x = f z x := by
  have h := hf.pull false
  change rollD σ (fun z y => roll _ z (readout σ z y)) z x = _
  rw [rollD_read h.roll.rich hx, dif_roll h.rich hx.spun]
  exact congrArg (f z) hx.twice

theorem flow_sub (f g : Plant Bobbin A) :
    flow σ (f - g) = flow σ f - flow σ g := by
  funext z x
  rw [Pi.sub_apply, Pi.sub_apply]
  unfold flow roll integrand
  simp only [Pi.sub_apply, smul_sub, integralZ_sub]

/-- Pulse coordinate on a ray. -/
def nick (σ : Bool) : Plant Bobbin K :=
  fun z x => readout σ z x 0

theorem flow_off (hx : (leg σ).patch z x)
    (h : ∀ y, (leg σ).patch z y → nick σ z y = nick σ z x →
      chi y ∈ Set.uIcc wallAngle (chi x) → f z y = 0) :
    flow σ f z x = 0 := by
  unfold flow roll
  rw [hx.rot_angle, ← integralZ_zero (boxZ wallAngle (chi x))]
  apply integralZ_congr
  intro χ hχ
  unfold integrand
  have hχ' := segment hx.lane hχ
  have hy := hx.spun.path hχ'
  dsimp only [readout, rise]
  rw [h _ hy.spun, smul_zero]
  · unfold nick
    change readout σ z _ 0 = _
    rw [show readout σ z _ = _ from hy.twice]
    simp only [route, pt, ktx_zero]
  · rw [hy.rot_angle, chi_route _ hχ']
    exact boxZ_set_k _ _ ▸ hχ

theorem flow_congr {g : Plant Bobbin A} (hx : (leg σ).patch z x)
    (h : ∀ y, (leg σ).patch z y → f z y = g z y) :
    flow σ f z x = flow σ g z x := by
  have hz := flow_off (f:=f-g) hx (fun y hy _ _ => sub_eq_zero.mpr (h y hy))
  rw [flow_sub] at hz
  exact sub_eq_zero.mp hz

include R in
theorem drive_zero (hf : (leg σ).Rich f)
    (h : ∀ {z x}, (leg σ).patch z x → chi x = wallAngle → f z x = 0)
    (hd : ∀ {z x}, (leg σ).patch z x → rollD σ f z x = 0)
    (hx : (leg σ).patch z x) : f z x = 0 := by
  rw [← hx.twice]
  exact wall_unique (f:=fun z y => f z (spin σ false z y)) (hf.pull false) (fun hy he => h hy.spun (hy.rot_angle.trans he))
    (fun hy => (rollD_rise hf hy).symm.trans (hd hy.spun)) hx.spun

include R in
theorem drive_integrate {p} (hf : (leg σ).Rich f)
    (h : ∀ {z x}, (leg σ).patch z x → chi x = wallAngle → f z x = 0)
    {g} (hg : (leg σ).Crop p g)
    (hd : ∀ {z x}, (leg σ).patch z x → rollD σ f z x = g z x)
    (hx : (leg σ).patch z x) : f z x = flow σ g z x := by
  apply sub_eq_zero.mp
  refine drive_zero (hf.sub hg.flow.rich) (fun hy he =>
    sub_eq_zero.mpr ((h hy he).trans (flow_wall hg.rich hy he).symm)) (fun hy => ?_) hx
  refine ((hf.holAt hy).difZ_sub (hg.flow.holAt hy) _).trans ?_
  exact sub_eq_zero.mpr ((hd hy).trans (flow_euler hg hy).symm)

/-! ## Some basic fields and estimates -/

def fabric (z : Bobbin) := stone z.dial z.angle

namespace Garden.patch

variable (hx : (row σ k).patch z x)
include hx

theorem moat : x ∈ moat := .inl hx.lane

theorem tablet : Tablet z.dial := Spoke.tablet hx.volume

theorem symm : (fabric z x).IsSymm := hx.tablet.symm _ hx.moat

theorem det : (fabric z x).det ≠ 0 := (hx.tablet.det _ hx.moat).ne

theorem fabric_price : Price 0 (fabric z x) := hx.tablet.price _ hx.moat

theorem fabric_inv_price : Price 0 (fabric z x)⁻¹ := hx.tablet.inverse _ hx.moat

theorem ray_val : (rayUnit x).val = sdir x := by
  rw [rayUnit, KSph.val_toSph (krad_pos_iff.mp (root_eq x ▸ hx.pos)), sdir, root_eq]

theorem val_rad : valZ (srad x) = valZ (chi x) := by
  rw [← val_rho hx.afloat.sector, range_eq]
  zprice []

theorem rad_price : Price 0 (srad x) := by zprice [hx.val_rad, hx.afloat.price]
theorem rad_low : Low (s 800) (srad x) := by zprice [hx.val_rad, hx.afloat.low]

theorem factor : KSph.factor (ksp x) = 1 + K.cos (chi x) := by
  rw [factor_eq hx.afloat.sector, range_eq, mul_div_cancel_left₀ _ two_ne_zero,
    root_eq, krad_sq]
  rfl

theorem factor_price : ExactPrice 0 (KSph.factor (ksp x)) :=
  hx.factor ▸ sector_exact_factor hx.afloat.sector

theorem depth : kZ x = K.cos (chi x) := by
  change KSph.factor (ksp x) - 1 = _
  rw [hx.factor, add_sub_cancel_left]

theorem track : chi x ∈ track (c 160) :=
  kThick_anti (by price []) (voyage_track pilot_nonneg (lane_voyage pilot_nonneg hx.lane))

end Garden.patch

theorem stage_ok {ξ} (hv : Vol ξ) {p} (hp : DialTier p ξ) : (stage p ξ).OK :=
  let ⟨_,h⟩ := (Spoke.tablet hv).payload hp
  h.ready

theorem glyphOK {ξ} (hv : Vol ξ) {p} (hp : DialTier p ξ) :
    GlyphOK (Shade.plan p) Lens.tri Beacon.pilot.width :=
  (stage_ok hv hp).good

variable [DressBasic]

theorem Garden.patch.event (hx : (row σ k).patch z x) : Price 0 x := by
  rw [← StrandTheory.pack_off σ k z.dial z.angle x hx.lane]
  have h := (stage_ok hx.volume (DialTier.top _)).price
    (way σ) z.angle _ (rayUnit x) hx.track
  unfold pack
  refine Price.ktx ?_ ?_
  · have hw : Price 0 (way σ).val := by
      cases way σ <;> first | exact .one | exact .neg .one
    have hp : Price 0 pitch := by unfold pitch; zprice []
    cases k
    · exact hx.ticket
    have hh := (h.mono (show 0 ≤ _ by price [])).add
      (show Price 0 ((way σ).val * chi x) from by simpa using hw.mul hx.afloat.price)
    rw [sub_add_cancel] at hh
    exact hh.add (by simpa using hp.mul hx.ticket)
  · rw [range_eq, mul_div_cancel_left₀ _ two_ne_zero]
    simpa using hx.rad_price.smul (KSph.price_iff.mp (rayUnit x).price_zero)

theorem event_crop : (row σ k).Crop 0 (fun _ x => x) :=
  ⟨Sew.of_strung Strung.event, fun hx => hx.event⟩

theorem spin_crop : (row σ k).Crop 0 (spin σ k) :=
  event_crop.pull k

theorem fabric_crop : (leg σ).Crop 0 fabric :=
  ⟨Sew.of_strung Strung.stamp, fun hx => hx.fabric_price⟩

theorem direction_crop : (row σ k).Crop 0 (fun _ x => (rayUnit x).1) :=
  ⟨Sew.of_strung Strung.dir, fun _ => KSph.price_iff.mp (rayUnit _).price_zero⟩

theorem sdir_crop : (row σ k).Crop 0 (fun _ x => sdir x) :=
  direction_crop.congr fun hx => hx.ray_val

theorem chi_crop : (row σ k).Crop 0 (fun _ x => chi x) :=
  ⟨Sew.of_strung Strung.angle, fun hx => hx.afloat.price⟩

theorem ticket_crop : (row σ k).Crop 0 (fun z => off σ k z.dial z.angle) :=
  ⟨Sew.of_strung Strung.off_field, fun hx => hx.ticket⟩

theorem nick_crop : (leg σ).Crop 0 (nick σ) :=
  ticket_crop.pull true

/-! ## Optical fields -/

/-- A few basic regularity inputs from the cell theory. -/
class Batten : Prop where
  inv {σ : Bool} : (leg σ).Rich (fun z x => (fabric z x)⁻¹)
  radius {σ k : Bool} : (row σ k).Rich (fun _ x => srad x)
  radius_inv {σ k : Bool} : (row σ k).Rich (fun _ x => (srad x)⁻¹)
  factor {σ k : Bool} : (row σ k).Rich (fun _ x => KSph.factor (ksp x))
  factor_inv {σ k : Bool} : (row σ k).Rich (fun _ x => (KSph.factor (ksp x))⁻¹)

variable [Batten]

def lensU (σ : Bool) : Plant Bobbin K := fun z => Wire.u σ z.dial z.angle
def slope (σ : Bool) : Plant Bobbin X := fun z => Wire.grad σ z.dial z.angle
def ray (σ : Bool) : Plant Bobbin X := fun z => Wire.ray σ z.dial z.angle
def speed (σ : Bool) : Plant Bobbin K := fun z => Wire.speed σ z.dial z.angle
def rateU (σ : Bool) : Plant Bobbin K := fun z x => speed σ z x * (srad x)⁻¹

theorem inv_crop : (leg σ).Crop 0 (fun z x => (fabric z x)⁻¹) :=
  ⟨Batten.inv, fun hx => hx.fabric_inv_price⟩

theorem radius_crop : (row σ k).Crop 0 (fun _ x => srad x) :=
  ⟨Batten.radius, fun hx => hx.rad_price⟩

theorem radius_inv_crop : (row σ k).Crop (-(s 800 : ℝ)) (fun _ x => (srad x)⁻¹) :=
  ⟨Batten.radius_inv, fun hx => hx.rad_low.inv⟩

theorem factor_crop : (row σ k).Crop 0 (fun _ x => KSph.factor (ksp x)) :=
  ⟨Batten.factor, fun hx => hx.factor_price.price⟩

theorem factor_inv_crop : (row σ k).Crop 0 (fun _ x => (KSph.factor (ksp x))⁻¹) :=
  ⟨Batten.factor_inv, fun hx => (neg_zero (G:=ℝ)) ▸ hx.factor_price.low.inv⟩

theorem depth_crop : (row σ k).Crop 0 (fun _ x => kZ x) :=
  factor_crop.sub (.const .one)

theorem dr_crop : (row σ k).Crop 0 (fun _ x => dr x) :=
  Crop.zero.ktx sdir_crop

theorem dial_crop : (row σ k).Crop 0 (fun _ x => dialRad x) := by
  exact (radius_crop.smul dr_crop).mono (by simp)

theorem drive_crop : (leg σ).Crop (-(s 840 : ℝ)) (drive σ) := by
  exact ((spin_crop.along dial_crop).pull true).mono
    (show -_ ≤ (0 + (0 - (s 840 : ℝ))) by simp)

theorem pitch_free : Price 0 pitch := by unfold pitch; zprice []

theorem lens_crop : (leg σ).Crop 0 (lensU σ) :=
  ((Crop.const pitch_free).mul nick_crop).mono (by simp)

theorem sign_price (i) : Price 0 (KSph.sign i) := by
  cases i <;> first | exact .one | exact .neg .one

theorem dt_single : dt = (Pi.single 0 1 : X) := by
  funext i; fin_cases i <;> simp [dt, vec4]

theorem dt_price : Price 0 dt := by
  intro i; rw [dt_single, Pi.single_apply]; split; exact .one; exact .zero

theorem slope_crop : (leg σ).Crop 0 (slope σ) := by
  have h : (leg σ).Crop (0 - (leg σ).rate) (slope σ) :=
    Crop.pi fun i => lens_crop.der i
  refine ⟨h.rich, fun {z x} hx => ?_⟩
  have hs := hx.afloat.safe
  rw [bodyR, lt_div_iff₀ massUnit_pos, range_eq] at hs
  have low : Low 0 (1 - massUnit / srad x) := by
    have h : massUnit / srad x < 4 / 5 := (div_lt_iff₀ hx.pos).mpr (by linarith only [hs])
    have h : 1/5 < 1 - massUnit / srad x := by linarith only [h]
    zprice +sign [h]
  have est : Price 0 (Passage.approx σ x) := by
    unfold Passage.approx
    zprice [sign_price σ, dt_price, dr_crop.price hx, hx.factor_price,
      show Low 0 (1-mon (s 800) / srad x) from low]
  have e := ((hx.iris.gradient hx.mem).mono (show 0 ≤ _ by norm_num)).add est
  rw [sub_add_cancel] at e; exact e

theorem ray_crop : (leg σ).Crop 0 (ray σ) :=
  (inv_crop.mulVec slope_crop).mono (by simp)

theorem speed_crop : (leg σ).Crop 0 (speed σ) :=
  (dr_crop.dot ray_crop).mono (by simp)

theorem rate_crop : (leg σ).Crop (-(s 800 : ℝ)) (rateU σ) :=
  (speed_crop.mul radius_inv_crop).mono (by simp)

theorem Garden.patch.speed_price (hx : (leg σ).patch z x) :
    ExactPrice 0 (speed σ z x) := by
  have hs : ExactPrice 0 (KSph.sign σ) := by cases σ; exact .neg .one; exact .one
  zprice [hs, hx.factor_price, show Price 1000
    (speed σ z x + KSph.sign σ / KSph.factor (ksp x)) from hx.iris.speed hx.mem]

theorem Garden.patch.rate_ne (hx : (leg σ).patch z x) :
    rateU σ z x ≠ 0 :=
  mul_ne_zero hx.speed_price.ne_zero (inv_ne_zero hx.pos.ne')

theorem speed_inv_crop : (leg σ).Crop 0 (fun z x => (speed σ z x)⁻¹) := by
  have b : (leg σ).Crop 0 (fun _ x => -(KSph.sign σ * KSph.factor (ksp x))) :=
    ((Crop.const (sign_price σ)).mul factor_crop).neg.mono (by simp)
  apply row_complete.inv b _ (by norm_num : (0:ℝ) < 1000)
  refine ⟨(Rich.const _).sub (speed_crop.mul b).rich, fun {z x} hx => ?_⟩
  have hss : KSph.sign σ * KSph.sign σ = 1 := by cases σ <;> simp [KSph.sign]
  have hh := (hx.iris.speed hx.mem).mul ((sign_price σ).mul hx.factor_price.price)
  rw [add_mul, show KSph.sign σ / KSph.factor (ksp x) * _ = 1 by
    field_simp [hx.factor_price.ne_zero]; simpa [sq] using hss, add_comm _ (1:K)] at hh
  rw [mul_neg, sub_neg_eq_add]
  exact hh.mono (by norm_num : (1000:ℝ) ≤ _)

theorem rate_inv_crop : (leg σ).Crop 0 (fun z x => (rateU σ z x)⁻¹) :=
  ((radius_crop.mul speed_inv_crop).mono (by simp)).congr
    fun _ => by rw [rateU, mul_inv_rev, inv_inv]

theorem Garden.patch.slopeTime (hx : (leg σ).patch z x) :
    Price 1000 (slope σ z x 0 - 1) := by
  have h := (hx.iris.gradient hx.mem) 0
  rw [Pi.sub_apply, Passage.approx, Pi.sub_apply, Pi.smul_apply, dr, ktx_zero,
    smul_zero, sub_zero, dt_single, Pi.single_eq_same] at h
  exact h

theorem Garden.patch.time_price (hx : (leg σ).patch z x) :
    ExactPrice 0 (slope σ z x 0) := by zprice [hx.slopeTime]

theorem time_inv_crop : (leg σ).Crop 0 (fun z x => (slope σ z x 0)⁻¹) := by
  apply row_complete.inv (.const .one) _ (by norm_num : (0:ℝ) < 1000)
  simp only [mul_one]
  exact ⟨(Rich.const _).sub (slope_crop.node 0).rich, fun hx => .sub_symm hx.slopeTime⟩

/-! ## Ray direction -/

theorem Garden.patch.ray_drive (hx : (leg σ).patch z x) :
    ray σ z x = rateU σ z x • drive σ z x := by
  rw [← spin_dif_inv hx (ray σ z x)]
  have h := hx.iris.null hx.mem
  change difZ (spin σ true z) x (ray σ z x) = speed σ z x • dr (spin σ true z x) at h
  unfold drive readout rise
  erw [h, ← (spin_rich.holAt hx.spun).difZ_dir_smul,
    dialRad, hx.rot_radius, smul_smul, rateU, mul_assoc, inv_mul_cancel₀ hx.pos.ne', mul_one]

theorem Garden.patch.difU (hx : (leg σ).patch z x) (v : X) :
    difZ (lensU σ z) x v = slope σ z x ⬝ᵥ v :=
  dif_dot (lens_crop.holAt hx) v

theorem Garden.patch.slope_read (hx : (leg σ).patch z x) (v : X) :
    slope σ z x ⬝ᵥ v = pitch * difZ (readout σ z) x v 0 := by
  rw [← hx.difU]
  have h := (((spin_rich.holAt hx).hasDifZ v).linear
    (pitch • (LinearMap.proj 0 : X →ₗ[K] K))).difZ
  exact h

theorem Garden.patch.null (hx : (leg σ).patch z x) :
    slope σ z x ⬝ᵥ ray σ z x = 0 := by
  rw [hx.ray_drive, dotProduct_smul, hx.slope_read, dir_drive hx,
    dialRad, dr, Pi.smul_apply, ktx_zero, smul_zero, mul_zero, smul_zero]

theorem Garden.patch.ray_eq (hx : (leg σ).patch z x) :
    fabric z x *ᵥ ray σ z x = slope σ z x := by
  change _ *ᵥ ((fabric z x)⁻¹ *ᵥ slope σ z x) = _
  rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hx.det),
    Matrix.one_mulVec]

end

/-!
# Carrier phase on a leg

Reflecting proof (ADS G-end). Launching frequency and angular
tilt as prescribed by a recipe, with an eikonal correction to leave
a small enough null error. The correction requires just one integration
along rays. All terms respect the leg widths.
-/

open ZoomCalc Wave Wave.Pr Screen Filter Garden AxK
open Catalyst (Recipe Boll)
open scoped Matrix
open scoped FastAdd

section
variable [Zoom] {Z : Type} {D : Garden Z} {p : ℝ}

def ds (f : X → K) (x : X) : X := fun i => difZ f x (Pi.single i 1)

theorem Garden.Crop.ds [ArcTheory] {f : Plant Z K} (hf : D.Crop p f) :
    D.Crop (p-D.rate) (fun z => ds (f z)) :=
  pi (fun i => hf.der i)
theorem swap_pair {n : Type} [Fintype n] {A : Matrix n n K} (ha : A.IsSymm)
    (v w : n → K) :
    v ⬝ᵥ A *ᵥ w = w ⬝ᵥ A *ᵥ v := by
  rw [Matrix.dotProduct_mulVec, dotProduct_comm, ← Matrix.vecMul_transpose, ha.eq]

private theorem null_expand {a v w : X} {g : Matrix (Fin 4) (Fin 4) K} {t : K}
    (hg : g.IsSymm)
    (ha : a ⬝ᵥ g *ᵥ a = 0)
    (hb : 2*t*((v+w) ⬝ᵥ g *ᵥ a) = -(v ⬝ᵥ g *ᵥ v)) :
    (t • a + (v+w)) ⬝ᵥ g *ᵥ (t • a + (v+w)) =
      w ⬝ᵥ g *ᵥ (v+w) + w ⬝ᵥ g *ᵥ v := by
  simp only [Matrix.mulVec_add, Matrix.mulVec_smul, add_dotProduct,
    dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul, ha]
  rw [swap_pair hg a v, swap_pair hg a w, swap_pair hg v w]
  rw [add_dotProduct] at hb
  linear_combination hb
end

variable [Request] [Design] [Block] [Loom] [Dress] [Beacon] [Lens] [Shade]

-- Internal development towards RibbonTheory: we use a common workspace
-- (including calculus theories) in a group of lemmas.

set_option linter.unusedSectionVars false

variable [StrandTheory] [ArcTheory]

variable [Spoke] [ElemTheory] [IntegrationTheory] [GenericTheory]
variable [Wire] [WireOK] [DressBasic] [Batten]
variable {σ k : Bool} {z : Bobbin} {x : X}

open Capsule

theorem Garden.patch.rad_sq (_hx : (row σ k).patch z x) :
    srad x ^ 2 = ksp x ⬝ᵥ ksp x := by rw [root_eq, krad_sq]

theorem Garden.patch.radial_space (hx : (row σ k).patch z x) :
    HasDifZ ksp x (dialRad x) (ksp x) := by
  let L : X →ₗ[K] KV 3 := ⟨⟨ksp, fun _ _ => rfl⟩,fun _ _ => rfl⟩
  have h : HasDifZ ksp x (dialRad x) (ksp (dialRad x)) :=
    HasDifZ.id.linear L
  rwa [show ksp (dialRad x) = ksp x by rw [rad_eq hx.pos.ne', ksp_ktx]] at h

theorem Garden.patch.radial_radius (hx : (row σ k).patch z x) :
    HasDifZ srad x (dialRad x) (srad x) := by
  have h : HasDifZ (fun y => ksp y ⬝ᵥ ksp y) x (dialRad x) _ :=
    hx.radial_space.bilinear hx.radial_space (dotProductBilin K K)
  refine (h.sqrt (hx.rad_sq ▸ pow_pos hx.pos 2)).congr_value ?_
  change (ksp x ⬝ᵥ _ + ksp x ⬝ᵥ _) / (2 * srad x) = _
  rw [← hx.rad_sq]; field_simp [hx.pos.ne']; ring

theorem Garden.patch.radial_direction (hx : (row σ k).patch z x) :
    HasDifZ sdir x (dialRad x) 0 := by
  refine ((hx.radial_radius.inv hx.pos.ne').smul hx.radial_space).congr_value ?_
  rw [← add_smul, show -srad x / srad x ^ 2 + (srad x)⁻¹ = 0 by
    field_simp [hx.pos.ne']; ring, zero_smul]

/-- Wall-label angular coordinate. -/
def pole (σ : Bool) : Plant Bobbin (KV 3) := fun z x => sdir (readout σ z x)

theorem pole_crop : (leg σ).Crop 0 (pole σ) :=
  sdir_crop.pull true

theorem Garden.patch.roll_pole (hx : (leg σ).patch z x) :
    rollD σ (pole σ) z x = 0 :=
  (rollD_read sdir_crop.rich hx).trans hx.spun.radial_direction.difZ

theorem Garden.patch.hit_label (hx : (leg σ).patch z x)
    (he : chi x = Pulse.wallAngle) :
    nick σ z x = off σ true z.dial z.angle x ∧ pole σ z x = (rayUnit x).1 := by
  have hf := hx.iris.wall true _ (rayUnit x) hx.ticket
  rw [← he, StrandTheory.pack_off _ _ _ _ _ hx.lane] at hf
  change readout σ z x = ktx _ (_ • (rayUnit x).1) at hf
  constructor
  · rw [nick, hf, ktx_zero]; rfl
  · rw [pole, sdir, hx.rot_radius, hf, ksp_ktx,
      range_eq, mul_div_cancel_left₀ _ two_ne_zero, inv_smul_smul₀ hx.pos.ne']

theorem row_rate : (row σ k).rate = (s 840 : ℝ) := rfl

variable [Capsule]

/-- Working frequency range, and wall normalization. -/
class Hertz where
  J : ℝ
  high : (s 900 : ℝ) ≤ J
  normal : ExactPrice 0 lam

variable [Hertz]
export Hertz (J)

/-- Main frequency factor. -/
def freq (R : Recipe) : K := mon (-J) * R.b * lam

theorem freq_price {R} (hR : R ∈ Boll) : ExactPrice (-J) (freq R) := by
  simpa only [freq, add_zero] using ((ExactPrice.mon (-J)).mul hR.1).mul Hertz.normal

theorem freq_crop : (row σ k).Crop (-J) (fun z _ => freq z.recp) :=
  (((Crop.const (Price.mon (-J))).mul recipe_crop.fst.fst).mul (.const Hertz.normal.price)).mono
    (by simp)

theorem freq_inv_crop : (row σ k).Crop J (fun z _ => (freq z.recp)⁻¹) := by
  simp only [freq, mul_inv_rev]
  exact ((Crop.const Hertz.normal.inv.price).mul
    (recipe_inv.mul (.const (ExactPrice.mon (-J)).inv.price))).mono (by simp)

def tilt (σ : Bool) : Plant Bobbin K :=
  fun z x => mon (-(J * (51/100))) * (z.recp.d ⬝ᵥ pole σ z x)

/-- Source for the eikonal correction. -/
def detune (σ : Bool) : Plant Bobbin K :=
  fun z x =>
    let v := ds (tilt σ z) x;
    -((2:K)⁻¹ * (rateU σ z x)⁻¹ * (freq z.recp)⁻¹ *
      (v ⬝ᵥ ((fabric z x)⁻¹ *ᵥ v)))

def echo (σ : Bool) : Plant Bobbin K := flow σ (detune σ)

def drift (σ : Bool) : Plant Bobbin K := tilt σ + echo σ

def tune (σ : Bool) : Plant Bobbin K :=
  fun z x => freq z.recp * lensU σ z x + drift σ z x

theorem tilt_crop : (leg σ).Crop (-(J * (51/100))) (tilt σ) :=
  ((Crop.const (Price.mon _)).mul (recipe_crop.fst.snd.dot pole_crop)).mono (by simp)

theorem half_price : Price 0 (2:K)⁻¹ := by zprice []

theorem detune_crop : (leg σ).Crop (-0.03 * J) (detune σ) :=
  ((((Crop.const half_price).mul rate_inv_crop).mul freq_inv_crop).mul
    (tilt_crop.ds.dot (inv_crop.mulVec tilt_crop.ds))).neg.mono
     (by rw [row_rate]; price [Hertz.high])

theorem echo_crop : (leg σ).Crop (-0.03 * J) (echo σ) :=
  detune_crop.flow

theorem drift_crop : (leg σ).Crop (-0.51 * J) (drift σ) :=
  (tilt_crop.addm echo_crop).mono (by price [Hertz.high])

theorem tune_crop : (leg σ).Crop (-J) (tune σ) :=
  ((freq_crop.mul lens_crop).addm drift_crop).mono (by price [Hertz.high])

namespace Garden.patch

variable (hx : (leg σ).patch z x)
include hx

theorem tune_wall (he : chi x = Pulse.wallAngle) :
    tune σ z x =
      z.recp.phase J (lam * Pulse.pitch * off σ true z.dial z.angle x) (rayUnit x).1 := by
  obtain ⟨ha,hb⟩ := hx.hit_label he
  unfold tune drift
  rw [Pi.add_apply, Pi.add_apply, echo, flow_wall detune_crop.rich hx he, add_zero,
    tilt, hb, Recipe.phase, freq, ← ha]
  change _ * (Pulse.pitch * nick σ z x) + _ = _
  simp only [mul_assoc]

theorem ds_tune :
    ds (tune σ z) x = freq z.recp • slope σ z x + ds (drift σ z) x := by
  funext i
  have h := ((HasDifZ.const (freq z.recp)).mul
    ((lens_crop.holAt hx).hasDifZ (Pi.single i 1))).add ((drift_crop.holAt hx).hasDifZ _)
  rw [zero_mul, zero_add] at h
  exact h.difZ

theorem ds_drift :
    ds (drift σ z) x = ds (tilt σ z) x + ds (echo σ z) x :=
  funext fun _ => (tilt_crop.holAt hx).difZ_add (echo_crop.holAt hx) _

theorem roll_tilt : rollD σ (tilt σ) z x = 0 := by
  let L : KV 3 →ₗ[K] K := mon (-(J * (51/100))) • (dotProductBilin K K z.recp.d)
  have h : HasDifZ (pole σ z) x (drive σ z x) 0 :=
    ((pole_crop.holAt hx).hasDifZ _).congr_value hx.roll_pole
  exact (h.linear L).difZ.trans (map_zero L)

theorem roll_drift : rollD σ (drift σ) z x = detune σ z x :=
  ((tilt_crop.holAt hx).difZ_add (echo_crop.holAt hx) _).trans
    ((congrArg₂ (·+·) hx.roll_tilt (flow_euler detune_crop hx)).trans (zero_add _))

theorem tune_eikonal :
    ds (tune σ z) x ⬝ᵥ (fabric z x)⁻¹ *ᵥ ds (tune σ z) x =
      ds (echo σ z) x ⬝ᵥ (fabric z x)⁻¹ *ᵥ ds (drift σ z) x +
      ds (echo σ z) x ⬝ᵥ (fabric z x)⁻¹ *ᵥ ds (tilt σ z) x := by
  have h : ds (drift σ z) x ⬝ᵥ drive σ z x = detune σ z x :=
    (dif_dot (drift_crop.holAt hx) _).symm.trans hx.roll_drift
  rw [hx.ds_tune, hx.ds_drift]
  apply null_expand hx.symm.inv hx.null
  rw [← hx.ds_drift, show _ *ᵥ _ = ray σ z x from rfl, hx.ray_drive, dotProduct_smul,
    h, smul_eq_mul]
  unfold detune
  dsimp only
  field_simp [(freq_price hx.boll).ne_zero, hx.rate_ne]

end Garden.patch

theorem eikonal_crop : (leg σ).Crop (-0.55 * J) (fun z x =>
    ds (tune σ z) x ⬝ᵥ (fabric z x)⁻¹ *ᵥ ds (tune σ z) x) := by
  refine Crop.congr ((Crop.addm
    (echo_crop.ds.dot (inv_crop.mulVec drift_crop.ds))
    (echo_crop.ds.dot (inv_crop.mulVec tilt_crop.ds))).mono ?_) (fun hx => hx.tune_eikonal.symm)
  rw [row_rate]; price [Hertz.high]

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Launch.Unary
