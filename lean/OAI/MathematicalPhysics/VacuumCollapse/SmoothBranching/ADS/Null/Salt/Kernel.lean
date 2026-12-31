module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.APITieKernel
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.APITieAtom
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.APISite
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsLocalGeo
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ReflectCommonEmptyFrameESU
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.Diag.DiagPhaseBand
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.APIKitSizeAPI

/-!
# The tie kernel

Compare ADS Xflat; here we only need basic properties. Applying the
deformation estimates with all points fixed gives the kernel bound.
Deforming them independently also gives joint smoothness (here we
just use a large budget). The kernel is real and periodic, and lives
in the source chart.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.Salt

set_option autoImplicit false

@[expose] public section
noncomputable section

section
open scoped Extensions.Matrix

open Ultra RM Years Action Micro Matrix Filter
open scoped Matrix.Norms.Elementwise Topology ContDiff ComplexConjugate
open scoped FastInstances FastInstances.Normed FastInstances.Elementwise

sb_fix_matrix

/-! ## Smoothness criterion -/

abbrev Ambient := ℝ × V 4

def retract (x : Ambient) : ESU := (x.1, sph.toSph x.2)

theorem retract_incl (x : ESU) : retract (ESU.incl x) = x :=
  Prod.ext rfl (sph.toSph_incl _)

section
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [NormedAddCommGroup F] [NormedSpace ℝ F]

def Plot (a : E) (x : E → ESU) : Prop := ContDiffAt ℝ ∞ (ESU.incl ∘ x) a

theorem retract_smooth {f : ESU → F} {p : ESU} (hf : CmAt ESU ∞ f p) :
    ContDiffAt ℝ ∞ (f ∘ retract) (ESU.incl p) := by
  have h : CdAt (line ×ᵐ flat 4) ESU ∞ retract (ESU.incl p) :=
    CdAt.prodMap _ reg_line.id.cdAt (sph.cdAt_toSph (sph.incl_ne_zero _))
  rw [← retract_incl p] at hf
  exact (cmAt_iff_contDiffAt (line ×ᵐ flat 4)).mp (hf.comp
    (M := line ×ᵐ flat 4) (p := retract) _ h)

theorem Plot.post {a : E} {x : E → ESU} (hx : Plot a x)
    {f : ESU → F} (hf : CmAt ESU ∞ f (x a)) :
    ContDiffAt ℝ ∞ (fun v => f (x v)) a :=
  ((retract_smooth hf).comp (f := ESU.incl ∘ x) a hx).congr_of_eventuallyEq
    (.of_forall fun _ => (congrArg f (retract_incl _)).symm)

theorem plot_retract (x : ESU) : Plot (ESU.incl x) retract :=
  retract_smooth ESU.cm_incl.cmAt

theorem plot_const (a : E) (x : ESU) : Plot a (fun _ => x) :=
  contDiffAt_const

theorem Plot.comp {a : E} {g : E → F} {x : F → ESU}
    (hx : Plot (g a) x) (hg : ContDiffAt ℝ ∞ g a) :
    Plot a (x ∘ g) :=
  ContDiffAt.comp (f := g) (g := ESU.incl ∘ x) _ hx hg

theorem cmAt_of_retract {f : ESU → F} {p : ESU}
    (h : ContDiffAt ℝ ∞ (f ∘ retract) (ESU.incl p)) :
    CmAt ESU ∞ f p := by
  simpa only [Function.comp_assoc, show retract ∘ ESU.incl = id from funext retract_incl,
    Function.comp_id] using ESU.cm_incl.cmAt.postcomp h

end

/-- Joint smoothness of the kernel. -/
def Smooth (K : TieTensor) : Prop :=
  ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {v : E} {x y z : E → ESU}, Plot v x → Plot v y → Plot v z →
      ContDiffAt ℝ ∞ (fun u => K (x u) (y u) (z u)) v

abbrev Cube := Ambient × Ambient × Ambient

def over (K : TieTensor) (v : Cube) :=
  K (retract v.1) (retract v.2.1) (retract v.2.2)

def place (x y z : ESU) : Cube := (ESU.incl x, ESU.incl y, ESU.incl z)

theorem over_place (K : TieTensor) (x y z) : over K (place x y z) = K x y z := by
  simp only [over, place, retract_incl]

theorem smooth_iff {K : TieTensor} :
    Smooth K ↔ ∀ x y z, ContDiffAt ℝ ∞ (over K) (place x y z) := by
  constructor
  · intro h x y z
    refine h (Plot.comp (x := retract) ?_ contDiffAt_fst) (Plot.comp (x := retract) ?_ contDiffAt_snd.fst)
      (Plot.comp (x := retract) ?_ contDiffAt_snd.snd)
    · exact plot_retract x
    · exact plot_retract y
    · exact plot_retract z
  · intro h E _ _ v x y z hx hy hz
    have h₀ : ContDiffAt ℝ ∞ (fun u => place (x u) (y u) (z u)) v :=
      ContDiffAt.prodMk hx (ContDiffAt.prodMk hy hz)
    refine (ContDiffAt.comp v (g := over K) ?_ h₀).congr_of_eventuallyEq
      (.of_forall fun _ => (over_place ..).symm)
    exact h _ _ _

theorem Smooth.continuous {K : TieTensor} (h : Smooth K) :
    Continuous (fun u : ESU × ESU × ESU => K u.1 u.2.1 u.2.2) := by
  refine continuous_iff_continuousAt.mpr fun u => ?_
  have hi : Continuous ESU.incl := ESU.cm_incl (k := 0) |>.continuous
  have h₀ : ContinuousAt (fun u => place u.1 u.2.1 u.2.2) u :=
    ((hi.comp continuous_fst).prodMk ((hi.comp continuous_snd.fst).prodMk (hi.comp continuous_snd.snd))).continuousAt
  refine (ContinuousAt.comp (g := over K) ?_ h₀).congr
    (.of_forall fun _ => over_place ..)
  exact (smooth_iff.mp h _ _ _).continuousAt

/-! ## Extracting qualitative smoothness -/

private theorem all_bound (x : ℕ → Hy ℝ) {y : Hy ℝ} (hy : Ev (0 < y)) :
    ∀ᶠ b : Budget in atTop, ∀ n, (x n) ≲[b] y := by
  let H : Hy ℝ := ∑ n ∈ Finset.range (fresh 0), |x n| / |y|
  filter_upwards [eventually_ge_atTop (Budget.poly 0 H)] with b hb
  intro n
  apply Budget.of_at b (C := |x n| / |y|)
  · apply hb
    refine ⟨1, .const _, ?_⟩
    filter_upwards [(huge_fresh (k := 0)).const_lt n] with i hi
    rw [abs_of_nonneg (by positivity : 0 ≤ |x n| / |y|), Real.rpow_one]
    apply le_max_of_le_right
    exact Finset.single_le_sum (f := fun j => |x j| / |y|) (fun _ _ => by positivity)
      (Finset.mem_range.mpr (Nat.cast_lt.mp hi))
  · filter_upwards [hy] with i hi
    rw [div_mul_cancel₀ _ (abs_ne_zero.mpr hi.ne')]

section

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [NormedAddCommGroup F] [NormedSpace ℝ F]

private theorem cap_large {f : Hy (E → F)} (h : Ev (ContDiffAt ℝ ∞ f 0))
    {A : Hy ℝ} (hA : Ev (0 < A)) :
    ∀ᶠ b : Budget in atTop, CapJet b A f :=
  (all_bound (fun n => jnorm n f 0) hA).mono fun _ hb =>
    ⟨fun n => ⟨h.mono fun h => h.of_le (WithTop.coe_le_coe.mpr le_top), hb n⟩, fun _ => h⟩

private theorem beam_large {x : Hy (E → ESU)} (h : Ev (Plot 0 x)) :
    ∀ᶠ b : Budget in atTop, BeamPath b x :=
  cap_large (h.mono fun h => (h.fst.sub contDiffAt_const).prodMk h.snd)
    (.of_forall zero_lt_one)

private theorem tight_one {b : Budget} {k : Hy ℝ} {d : Hy (E → V 4)}
    (hs : Ev (‖d 0‖ ≤ 0.9))
    (hr : CapJet b (k⁻¹ + ‖d 0‖ ^ 2) (fun u => d u - d 0)) : Tight b k (fun _ => 1) d where
  small := hs
  starts := .of_forall rfl
  linear := JAt.const (Budget.of_bound _ (.const _))
  residual := by simp only [transpose_one, one_mulVec]; exact hr

end

variable [Request] [Design] [Scene]

theorem deck_sub [UIdx] {c : Patch} {x y : ESU} (hx : OnDeck c x) (hy : OnDeck c y) :
    ‖c.focus x - c.focus y‖ ≤ 0.9 :=
  (norm_sub_le ..).trans ((add_le_add hx.2 hy.2).trans (by norm_num))

section

variable [LocalGeoAPI]

theorem deck_smooth [UIdx] {c : Patch} {x : ESU} (hx : OnDeck c x) :
    CmAt ESU ∞ c.focus x :=
  (c.cdAt_focus hx.1 (hx.2.trans (by norm_num))).cmAt

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem tight_large {x y : Hy (E → ESU)} {c : Hy Patch}
    {k : Hy ℝ} (hk : Ev (0 < k)) (hx : Ev (Plot 0 x)) (hy : Ev (Plot 0 y)) :
    ∀ᶠ b : Budget in atTop,
      Ev (OnDeck c (x 0)) → Ev (OnDeck c (y 0)) →
      Tight b k (fun _ => 1) (fun u => c.focus (x u) - c.focus (y u)) := by
  by_cases h : Ev (OnDeck c (x 0)) ∧ Ev (OnDeck c (y 0))
  case neg => exact .of_forall fun _ a b => (h ⟨a, b⟩).elim
  have hs := (h.1.and h.2).mono fun h => deck_sub h.1 h.2
  let d : Hy (E → V 4) := fun u => c.focus (x u) - c.focus (y u)
  have hd : Ev (ContDiffAt ℝ ∞ (fun u => d u - d 0) 0) := by
    filter_upwards [hx, hy, h.1, h.2] with i hx hy hx₀ hy₀
    exact ((hx.post (deck_smooth hx₀)).sub (hy.post (deck_smooth hy₀))).sub contDiffAt_const
  have hp : Ev (0 < k⁻¹ + ‖d 0‖ ^ 2) := hk.mono fun hk => by positivity
  exact (cap_large hd hp).mono fun _ hb _ _ => tight_one hs hb

variable [Span] [Stage] [TieSym] [PhysicalBeamAPI]
variable {s : Hy Tile} {k p : Hy ℝ}
variable (hk : CapScales k (s.aperture k)) (hp : CapScales p (s.aperture k))
variable (hw : Ev (Cm ESU ∞ fun y => s.weight y * smoothSign k y))
include hk hp hw

private theorem kernel_path [FiniteDimensional ℝ E] {x y z : Hy (E → ESU)}
    (hx : Ev (Plot 0 x)) (hy : Ev (Plot 0 y)) (hz : Ev (Plot 0 z)) :
    Ev (ContDiffAt ℝ ∞ (fun u => tieKernel s k p (x u) (y u) (z u)) 0) := by
  have he : Ev (ContDiffAt ℝ ∞ (fun u => s.weight (y u) * smoothSign k (y u)) 0) :=
    (hw.and hy).mono fun h => h.2.post h.1.cmAt
  let : Nonempty Budget := ⟨.base⟩
  apply (eventually_const (f := (atTop : Filter Budget))).mp
  filter_upwards [beam_large hx, beam_large hy, beam_large hz,
    tight_large (c := s.chart) hk.k_pos hx hy,
    tight_large (c := s.chart) hp.k_pos hy hz, cap_large he (.of_forall zero_lt_one)]
    with b x₁ y₁ z₁ d₁ d₂ w₁
  refine (PhysicalBeamAPI.kernel_jet s hk hp x₁ y₁ z₁ w₁ (fun h => ?_) 0).sm
  rw [ev_and, ev_and] at h
  exact ⟨_, d₁ h.1 h.2.1, d₂ h.2.1 h.2.2⟩

private theorem kernel_smooth :
    Ev (Smooth (tieKernel s k p)) := by
  suffices Ev (∀ x y z, ContDiffAt ℝ ∞ (over (tieKernel s k p)) (place x y z)) from
    this.mono fun h => smooth_iff.mpr h
  apply ev_forall.mpr
  intro x
  apply ev_forall.mpr
  intro y
  apply ev_forall.mpr
  intro z
  let g : Hy (Cube → Cube) := fun u => u + place x y z
  suffices Ev (ContDiffAt ℝ ∞ (fun u => over (tieKernel s k p) (g u)) 0) by
    filter_upwards [this] with i hi
    let v := place x y z
    change ContDiffAt ℝ ∞ _ v
    have ha : ContDiffAt ℝ ∞ (fun u => u - v) v :=
      contDiffAt_id.sub contDiffAt_const
    rw [← sub_self v] at hi
    simpa only [g, v, Function.comp_def, sub_add_cancel] using hi.comp (f := fun u => u - v) v ha
  have hg [UIdx] : ContDiffAt ℝ ∞ g 0 := contDiffAt_id.add contDiffAt_const
  have hz [UIdx] : g 0 = place x y z := zero_add _
  refine kernel_path hk hp hw
    (.of_forall <| Plot.comp (x := retract) ?_ hg.fst)
    (.of_forall <| Plot.comp (x := retract) ?_ hg.snd.fst)
    (.of_forall <| Plot.comp (x := retract) ?_ hg.snd.snd)
  all_goals rw [hz]; exact plot_retract _

end

/-! ## Fixed arguments -/

omit [Request] [Design] [Scene] in
private theorem beam_fixed (x : Hy ESU) :
    BeamPath .base (fun _ : ℝ => x) := by
  apply JAt.const
  rw [Budget.bound_base]
  refine .of_le (.of_forall (norm_nonneg _)) (.of_forall ?_)
  intro i
  rw [Prod.norm_def, sub_self, norm_zero]
  exact max_le zero_le_one ((norm_le_rad _).trans (sph.rad_incl _).le)

private theorem tight_fixed {c : Hy Patch} {x y : Hy ESU}
    (hx : Ev (OnDeck c x)) (hy : Ev (OnDeck c y)) (k : Hy ℝ) :
    Tight .base k (fun _ : ℝ => 1) (fun _ => c.focus x - c.focus y) := by
  apply tight_one
  · filter_upwards [hx, hy] with i hx hy
    exact deck_sub hx hy
  simp only [sub_self]
  exact JAt.zero

private theorem kernel_fixed [Span] [Stage] [TieSym] [PhysicalBeamAPI]
    {s : Hy Tile} {k p : Hy ℝ}
    (hk : CapScales k (s.aperture k)) (hp : CapScales p (s.aperture k))
    (x y z : Hy ESU) (h : Ev (‖s.weight y * smoothSign k y‖ ≤ 1)) (j : ℕ) :
    ‖tieKernel s k p x y z‖ ≲
      k ^ 3 * p ^ 4 /
        (1 + k * s.aperture k * cdist x y + p * s.aperture k * cdist y z) ^ j := by
  rw [← Budget.bound_base]
  refine (PhysicalBeamAPI.kernel_jet s hk hp (beam_fixed x) (beam_fixed y) (beam_fixed z)
    (JAt.const ?_) (fun he => ?_) j).val
  · rw [Budget.bound_base]
    exact .of_le (.of_forall (norm_nonneg _)) h
  · rw [ev_and, ev_and] at he
    exact ⟨_, tight_fixed he.1 he.2.1 _, tight_fixed he.2.1 he.2.2 _⟩

private theorem curtain_support [UIdx] [LocalGeoAPI] {s : Tile} {x : ESU}
    (hx : s.curtain x ≠ 0) : OnDeck s.chart x := by
  rw [Tile.curtain, Patch.pushFn] at hx
  split_ifs at hx with h
  · refine ⟨h, ?_⟩
    by_contra! hs
    simp [meshCap_eq_zero ((show (1 : ℝ)/4 ≤ 0.25 by norm_num).trans hs.le)] at hx
  · contradiction

private theorem make_exact [UIdx] [Horizon] [StagePt] [TieSym] [LocalGeoAPI] [BeamAPI]
    {s : Tile} {k p : ℝ}
    (hg : Per (bothSolder pump)) (hw : Per s.weight) (hs : Per (smoothSign k))
    (h : Smooth (tieKernel s k p)) : KernelExact s k p := by
  have hc : Per s.curtain := s.chart.per_pushFn _ _
  constructor
  · exact h.continuous
  · intro y z x
    dsimp only
    rw [BeamAPI.kernel_eq, BeamAPI.kernel_eq, hc, s.chart.per_focus]
  · intro x z y
    dsimp only
    rw [BeamAPI.kernel_eq, BeamAPI.kernel_eq, hc, hw, hs, hg, s.chart.per_focus]
    rfl
  · intro x y z
    rw [BeamAPI.kernel_eq, BeamAPI.kernel_eq, hc, s.chart.per_focus]
  · intro x y z hn
    rw [BeamAPI.kernel_eq] at hn
    obtain ⟨n₁,n₂⟩ := mul_ne_zero_iff.mp (left_ne_zero_of_smul hn)
    obtain ⟨n₃,hw⟩ := mul_ne_zero_iff.mp n₁
    obtain ⟨nx,ny⟩ := mul_ne_zero_iff.mp n₂
    exact ⟨hw, curtain_support nx, curtain_support ny,
      curtain_support (right_ne_zero_of_mul n₃)⟩

/-- Horizon dependence. -/
theorem kernel_factor [UIdx] [StagePt] [TieSym] [BeamAPI] (s : Tile) (k p : ℝ) :
    ∃ K : TieTensor, ∀ [Horizon], tieKernel s k p = s.factor tT • K := by
  refine ⟨fun x y z =>
    ((s.curtain y * s.curtain z) * (s.bump y * smoothSign k y) *
      (s.curtain x * s.curtain y)) •
    tieBeam y.2 (bothSolder pump y) (s.aperture k) (s.chart.freq (s.chart.focus y)) k p
      (s.chart.focus x - s.chart.focus y) (s.chart.focus y - s.chart.focus z), ?_⟩
  intro _
  funext x y z
  rw [BeamAPI.kernel_eq, Tile.weight, Pi.smul_apply, Pi.smul_apply, Pi.smul_apply,
    ← mul_smul]
  congr 1
  ac_rfl

def RealKernel (K : TieTensor) : Prop :=
  ∀ x y z i j l, conj (K x y z i j l) = K x y z i j l

private theorem kernel_real [Stage] [TieSym] [BeamAPI] [StageDuo] :
    Ev (∀ (y x z : ESU) [Horizon] (s : Tile) (k p : ℝ), s.aperture k ∈ Set.Ioc (0 : ℝ) 1 →
      ∀ i j l, conj (tieKernel s k p x y z i j l) = tieKernel s k p x y z i j l) := by
  apply ev_forall.mpr
  intro y
  have he : ‖bothSolder pump y - 1‖ ≺ 1 := by
    refine Bound.trans_strict (.of_le (.of_forall (norm_nonneg _)) ?_) kitSize_small
    filter_upwards [StageDuo.bound] with _ h
    simpa only [Ederivs_nil] using h [] (by decide) y
  filter_upwards [BeamAPI.symmetry he] with _ hg
  intro x z _ s k p ha i j l
  rw [BeamAPI.kernel_eq, Pi.smul_apply, Matrix.smul_apply, Complex.real_smul,
    map_mul, Complex.conj_ofReal, (hg _ _ _ _ _ ha _ _).2]

/-! ## On the tiling -/

variable [Pace] [Mosaic]

structure Here (s : Hy Tile) (k : Hy ℝ) : Prop where
  one : Ev (1 ≤ k)
  tiles : Ev (s ∈ Null.tiles k)

omit [Request] [Design] [Scene] [Pace] [Mosaic] in
theorem aperture {s : Hy Tile} {k p : Hy ℝ} (hk : Ev (1 ≤ k)) (hp : Ev (k ≤ p))
    (hs : Ev (s.R ∈ Set.Ioc (0 : ℝ) 1)) : CapScales p (s.aperture k) := by
  have hk' := hk.mono fun hk => zero_lt_one.trans_le hk
  have ha : Ev (1 ≤ 1 + k * s.R) :=
    (hk'.and hs).mono fun h => le_add_of_nonneg_right (mul_nonneg h.1.le h.2.1.le)
  constructor
  · exact (hk'.and hp).mono fun h => h.1.trans_le h.2
  · exact ha.mono fun h => Real.rpow_pos_of_pos (zero_lt_one.trans_le h) _
  · exact ha.mono fun h => Real.rpow_le_one_of_one_le_of_nonpos h (by norm_num)
  · apply Bound.of_at 2
    filter_upwards [ha, hk, hp, hk', hs] with i ha hk hp hk' hs
    have hb := zero_lt_one.trans_le ha
    rw [abs_one, abs_of_nonneg (mul_nonneg (hk'.trans_le hp).le (sq_nonneg _)), ← mul_assoc]
    have he : 1 + k * s.R ≤ 2 * p := (two_mul p).symm ▸
      add_le_add (hk.trans hp) ((mul_le_of_le_one_right hk'.le hs.2).trans hp)
    apply le_trans _ (mul_le_mul_of_nonneg_right he (sq_nonneg _))
    rw [Tile.aperture, ← Real.rpow_mul_natCast hb.le]
    nth_rw 1 [← Real.rpow_one (1 + k * s.R)]
    rw [← Real.rpow_add hb]
    exact Real.one_le_rpow ha (by norm_num)

namespace Here
variable [SiteAPI] {s : Hy Tile} {k : Hy ℝ} (h : Here s k)
include h

theorem site : ∃ C : ℝ, 1 ≤ C ∧ Ev (Site C ⟨k,s,false⟩) := by
  obtain ⟨C,hc,he⟩ := SiteAPI.sites
  refine ⟨C,hc,?_⟩
  filter_upwards [he,h.one,h.tiles] with i he ho ht
  exact he.2.1 _ ho ht

theorem shape : Ev (s.Shape k) := h.site.choose_spec.2.mono fun h => h.toShape

theorem cap_of {p : Hy ℝ} (hp : Ev (k ≤ p)) : CapScales p (s.aperture k) :=
  aperture h.one hp (h.shape.mono fun h => ⟨h.pos,h.hi⟩)

theorem cap : CapScales k (s.aperture k) := h.cap_of (.of_forall le_rfl)

variable [Span]

theorem weight_range : Ev (∀ x, ‖s.weight x * smoothSign k x‖ ≤ 1) := by
  obtain ⟨_,_,he⟩ := h.site
  filter_upwards [he] with i h
  intro x
  rw [Real.norm_eq_abs, abs_mul]
  have ⟨hw,hw'⟩ : 0 ≤ s.weight x ∧ s.weight x ≤ 1 := h.range x
  rw [abs_of_nonneg (show 0 ≤ s.weight x from hw)]
  exact (mul_le_of_le_one_left (abs_nonneg _) hw').trans (h.sign.le x)

theorem weight_cm : Ev (Cm ESU ∞ fun y => s.weight y * smoothSign k y) :=
  h.site.choose_spec.2.mono fun h => h.smooth.mul h.sign.smooth

variable [Stage] [TieSym]

theorem smooth [LocalGeoAPI] [PhysicalBeamAPI] {p : Hy ℝ} (hp : Ev (k ≤ p)) :
    Ev (Smooth (tieKernel s k p)) :=
  kernel_smooth h.cap (h.cap_of hp) h.weight_cm

theorem realKernel [BeamAPI] [StageDuo] (p : Hy ℝ) :
    Ev (RealKernel (tieKernel s k p)) := by
  filter_upwards [kernel_real, h.cap.a_pos, h.cap.a_le] with i hr ha ha'
  exact fun x y z => hr y x z s k p ⟨ha,ha'⟩

end Here

theorem kernelAPI [SiteAPI] [Stage] [StageCost] [TieSym] [LocalGeoAPI] [BeamAPI]
    [PhysicalBeamAPI] : TieKernelAPI where
  kernel_exact {_ s k p} hk := by
    have h : Here s k := ⟨hk.mono (·.1), hk.mono (·.2.2)⟩
    have hp : Ev (k ≤ p) := hk.mono (·.2.1)
    obtain ⟨_,_,hs⟩ := h.site
    filter_upwards [h.smooth hp, hs, Diag.per_bothSolder] with i hh hs hg
    exact make_exact hg hs.per hs.sign.per hh
  kernel_est {_ s k p} hk x y z j := by
    have h : Here s k := ⟨hk.mono (·.1), hk.mono (·.2.2)⟩
    exact kernel_fixed h.cap (h.cap_of (hk.mono (·.2.1))) x y z
      (h.weight_range.mono fun h => h _) j

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Null.Salt.kernelAPI

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.Salt
